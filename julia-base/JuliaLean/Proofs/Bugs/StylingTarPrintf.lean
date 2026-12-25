import JuliaLean.Core
import JuliaLean.Reasonable

/-!
# Refuted contracts: Stdlib & Core

Each section mirrors pinned Julia source (`@ f755f49a9e41380d7da126b3c1db9fe7f83dd027`) faithfully,
states a general public-API contract (`Prop`) together with its reasonable-input tier
(`PropReasonable` via `JuliaLean.Reasonable`), and proves both refutations with zero proof escapes.
-/

namespace JuliaLean.Proofs.Bugs.StylingTarPrintf

open JuliaLean JuliaLean.Reasonable

/-! ## Bug 1: `StyledStrings.SimpleColor` `show` / `repr` / `MIME"text/plain"` uses `rpad`
instead of `lpad`, multiplying every RGB channel `< 0x10` by 16 -/

namespace SimpleColorShowRpad

/-- Lowercase hexadecimal digit character for `0 ≤ n < 16`. -/
def hexDigitChar (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

/-- Exact model of `string(x::UInt8, base=16)` (no `pad` keyword): 1 hex digit for `x < 16`,
2 lowercase hex digits for `x ≥ 16`. -/
def hexStringUInt8 (x : UInt8) : List Char :=
  let n := x.toNat
  if n < 16 then
    [hexDigitChar n]
  else
    [hexDigitChar (n / 16), hexDigitChar (n % 16)]

/-- Exact model of `rpad(s, 2, '0')`: appends `'0'` on the right when `length(s) < 2`. -/
def rpad2Zero (cs : List Char) : List Char :=
  match cs with
  | [] => ['0', '0']
  | [c] => [c, '0']
  | _ => cs

/--
Julia source: stdlib/StyledStrings/src/faces.jl:29-32 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function SimpleColor(rgb::UInt32)
    b, g, r, _ = reinterpret(NTuple{4, UInt8}, htol(rgb))
    SimpleColor(r, g, b)
end
```
Exact model of `SimpleColor(rgb::UInt32)` returning `(r, g, b)`. -/
def simpleColorFromUInt32 (rgb : UInt32) : UInt8 × UInt8 × UInt8 :=
  let b : UInt8 := UInt8.ofNat (rgb.toNat % 256)
  let g : UInt8 := UInt8.ofNat ((rgb.toNat / 256) % 256)
  let r : UInt8 := UInt8.ofNat ((rgb.toNat / 65536) % 256)
  (r, g, b)

/--
Julia source: stdlib/StyledStrings/src/faces.jl:261-274 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function Base.show(io::IO, color::SimpleColor)
    show(io, SimpleColor)
    print(io, '(')
    if color.value isa RGBTuple
        (; r, g, b) = color.value
        print(io, "0x",
              rpad(string(r, base=16), 2, '0'),
              rpad(string(g, base=16), 2, '0'),
              rpad(string(b, base=16), 2, '0'))
    else
        show(io, color.value)
    end
    print(io, ')')
end
```
Exact model of the hex payload (`"0x" * rpad(r) * rpad(g) * rpad(b)`) printed inside
`SimpleColor(...)` by `show(io, color::SimpleColor)` (`repr(color)`). -/
def showSimpleColorPayload (r g b : UInt8) : List Char :=
  ['0', 'x'] ++ rpad2Zero (hexStringUInt8 r) ++ rpad2Zero (hexStringUInt8 g) ++ rpad2Zero (hexStringUInt8 b)

/--
Julia source: stdlib/StyledStrings/src/faces.jl:241-259 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function Base.show(io::IO, ::MIME"text/plain", color::SimpleColor)
    skiptype = get(io, :typeinfo, nothing) === SimpleColor
    skiptype || show(io, SimpleColor)
    skiptype || print(io, '(')
    if get(io, :color, false)::Bool
        print(io, AnnotatedString("■", [(region=1:1, label=:face, value=Face(foreground=color))]), ' ')
    end
    if color.value isa RGBTuple
        (; r, g, b) = color.value
        print(io, '#',
              rpad(string(r, base=16), 2, '0'),
              rpad(string(g, base=16), 2, '0'),
              rpad(string(b, base=16), 2, '0'))
    else
        print(io, color.value)
    end
    skiptype || print(io, ')')
    nothing
end
```
Exact model of the `#RRGGBB` payload printed by `show(io, MIME("text/plain"), color::SimpleColor)`. -/
def showSimpleColorPlainHex (r g b : UInt8) : List Char :=
  ['#'] ++ rpad2Zero (hexStringUInt8 r) ++ rpad2Zero (hexStringUInt8 g) ++ rpad2Zero (hexStringUInt8 b)

def hexCharVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Parse a Julia 6-digit `0xRRGGBB` hexadecimal literal as `UInt32` (as `Meta.parse` does
for `0x` followed by 6 hex digits). -/
def parseHexLiteral6 : List Char → Option UInt32
  | ['0', 'x', c1, c2, c3, c4, c5, c6] => do
    let d1 ← hexCharVal c1
    let d2 ← hexCharVal c2
    let d3 ← hexCharVal c3
    let d4 ← hexCharVal c4
    let d5 ← hexCharVal c5
    let d6 ← hexCharVal c6
    let v := (((((d1 * 16 + d2) * 16 + d3) * 16 + d4) * 16 + d5) * 16 + d6)
    pure (UInt32.ofNat v)
  | _ => none

/-- Evaluating `Meta.parse(repr(SimpleColor(r, g, b)))` parses the `0xRRGGBB` literal as `UInt32`
and passes it to `SimpleColor(::UInt32)`. -/
def roundtripShowSimpleColor (r g b : UInt8) : Option (UInt8 × UInt8 × UInt8) :=
  (parseHexLiteral6 (showSimpleColorPayload r g b)).map simpleColorFromUInt32

/-- Public-API contract (`Base.show` docstring, `base/show.jl`): `show(io, x)` (`repr(x)`)
should print a representation that parses and evaluates back to an equal `SimpleColor(r, g, b)`
for every RGB triple `(r, g, b)`. -/
def SimpleColorShowRoundtrip : Prop :=
  ∀ (r g b : UInt8), roundtripShowSimpleColor r g b = some (r, g, b)

/-- Reasonable-input tier: every RGB channel satisfies `ReasonableInt`. -/
def SimpleColorShowRoundtripReasonable : Prop :=
  ∀ (r g b : UInt8),
    ReasonableInt (r.toNat : Int) →
    ReasonableInt (g.toNat : Int) →
    ReasonableInt (b.toNat : Int) →
    roundtripShowSimpleColor r g b = some (r, g, b)

theorem SimpleColorShowRoundtripReasonable_weaken :
    SimpleColorShowRoundtrip → SimpleColorShowRoundtripReasonable := by
  intro h r g b _ _ _
  exact h r g b

/-- Concrete everyday witness: `SimpleColor(0x01, 0x02, 0x03)` prints `"SimpleColor(0x102030)"`
which evaluates to `SimpleColor(0x10, 0x20, 0x30)`. -/
theorem witness_show_rpad_corrupts :
    roundtripShowSimpleColor 1 2 3 = some (16, 32, 48) := by
  decide +kernel

theorem witness_plain_rpad_corrupts :
    showSimpleColorPlainHex 1 2 3 = ['#', '1', '0', '2', '0', '3', '0'] := by
  decide +kernel

theorem SimpleColorShowRoundtrip_refuted : ¬ SimpleColorShowRoundtrip := by
  intro h
  have bad := h 1 2 3
  rw [witness_show_rpad_corrupts] at bad
  cases bad

theorem SimpleColorShowRoundtripReasonable_refuted : ¬ SimpleColorShowRoundtripReasonable := by
  intro h
  have bad := h 1 2 3 (by decide) (by decide) (by decide)
  rw [witness_show_rpad_corrupts] at bad
  cases bad

end SimpleColorShowRpad

/-! ## Bug 2: `tryparse(SimpleColor, s)` throws `ArgumentError` instead of returning `nothing`
when a 7-byte `#`-prefixed string contains another `'#'` -/

namespace TryparseSimpleColorExtraHash

abbrev Bytes := List UInt8

def IsAscii (s : Bytes) : Prop :=
  ∀ b ∈ s, b.toNat < 128

def isHexByte (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102) || (65 ≤ b && b ≤ 70)

def isAsciiAlpha (b : UInt8) : Bool :=
  (97 ≤ b && b ≤ 122) || (65 ≤ b && b ≤ 90)

def hexByteVal (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b.toNat - 48)
  else if 97 ≤ b && b ≤ 102 then some (b.toNat - 97 + 10)
  else if 65 ≤ b && b ≤ 70 then some (b.toNat - 65 + 10)
  else none

/-- Exact model of `parse(UInt8, s, base=16)` on a 2-byte ASCII slice: throws `ArgumentError`
if either byte is not a hexadecimal digit. -/
def parseUInt8Hex2 (b1 b2 : UInt8) : Jl UInt8 :=
  match hexByteVal b1, hexByteVal b2 with
  | some d1, some d2 => .ok (UInt8.ofNat (d1 * 16 + d2))
  | _, _ => .error (.argumentError "invalid base 16 digit")

inductive ParsedSimpleColor where
  | rgb (r g b : UInt8)
  | named (s : Bytes)
  deriving Repr, DecidableEq

/--
Julia source: stdlib/StyledStrings/src/faces.jl:60-71 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function Base.tryparse(::Type{SimpleColor}, rgb::String)
    if ncodeunits(rgb) == 7 && first(rgb) == '#' &&
        all(∈(('#',) ∪ ('0':'9') ∪ ('a':'f') ∪ ('A':'F')), rgb)
        SimpleColor(parse(UInt8, rgb[2:3], base=16),
                    parse(UInt8, rgb[4:5], base=16),
                    parse(UInt8, rgb[6:7], base=16))
    elseif startswith(rgb, 'a':'z') || startswith(rgb, 'A':'Z')
        SimpleColor(Symbol(rgb))
    else
        nothing
    end
end
```
Faithful model of `Base.tryparse(::Type{SimpleColor}, rgb::String)` on ASCII strings.
Note line 62: `'#'` (byte `35`) is included in the character whitelist checked across all
characters of `rgb`, not just the leading character. -/
def tryparseSimpleColor (rgb : Bytes) : Jl (Option ParsedSimpleColor) :=
  match rgb with
  | [b0, b1, b2, b3, b4, b5, b6] =>
    if b0 == 35 && rgb.all (fun b => b == 35 || isHexByte b) then do
      let r ← parseUInt8Hex2 b1 b2
      let g ← parseUInt8Hex2 b3 b4
      let b ← parseUInt8Hex2 b5 b6
      pure (some (.rgb r g b))
    else if isAsciiAlpha b0 then
      .ok (some (.named rgb))
    else
      .ok none
  | b0 :: _ =>
    if isAsciiAlpha b0 then .ok (some (.named rgb)) else .ok none
  | [] => .ok none

/-- Public-API contract (`stdlib/StyledStrings/src/faces.jl:39-47`, `base/parse.jl:240-248`):
`tryparse(SimpleColor, rgb)` returns a `SimpleColor` or `nothing` and must not throw on any
valid ASCII string `rgb`. -/
def TryparseSimpleColorTotal : Prop :=
  ∀ (rgb : Bytes), IsAscii rgb → ∃ res, tryparseSimpleColor rgb = .ok res

/-- Reasonable-input tier: string length and every byte satisfy `ReasonableInt`. -/
def TryparseSimpleColorTotalReasonable : Prop :=
  ∀ (rgb : Bytes),
    ReasonableInt (rgb.length : Int) →
    (∀ b ∈ rgb, ReasonableInt (b.toNat : Int)) →
    IsAscii rgb →
    ∃ res, tryparseSimpleColor rgb = .ok res

theorem TryparseSimpleColorTotalReasonable_weaken :
    TryparseSimpleColorTotal → TryparseSimpleColorTotalReasonable := by
  intro h rgb _ _ hascii
  exact h rgb hascii

/-- Concrete everyday witness: `rgb = "#12#456"` (bytes `[35, 49, 50, 35, 52, 53, 54]`). -/
def witnessExtraHash : Bytes := [35, 49, 50, 35, 52, 53, 54]

theorem witnessExtraHash_throws :
    tryparseSimpleColor witnessExtraHash = .error (.argumentError "invalid base 16 digit") := by
  decide +kernel

theorem TryparseSimpleColorTotal_refuted : ¬ TryparseSimpleColorTotal := by
  intro h
  have hascii : IsAscii witnessExtraHash := by
    intro b hb
    simp only [witnessExtraHash, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨res, hres⟩ := h witnessExtraHash hascii
  rw [witnessExtraHash_throws] at hres
  cases hres

theorem TryparseSimpleColorTotalReasonable_refuted : ¬ TryparseSimpleColorTotalReasonable := by
  intro h
  have hbytes : ∀ b ∈ witnessExtraHash, ReasonableInt (b.toNat : Int) := by
    intro b hb
    simp only [witnessExtraHash, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hascii : IsAscii witnessExtraHash := by
    intro b hb
    simp only [witnessExtraHash, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨res, hres⟩ := h witnessExtraHash (by decide) hbytes hascii
  rw [witnessExtraHash_throws] at hres
  cases hres

end TryparseSimpleColorExtraHash

/-! ## Bug 3: `Tar.extract(...; copy_symlinks=true)` enters infinite recursion (`StackOverflowError`
/ OOM) in `Tar.link_target` on cyclic symlinks with a path suffix (e.g. `a -> a/b`) -/

namespace TarCyclicSymlinkRecursion

/-- Entry recorded in `paths::Dict{String, PathInfo}` inside `Tar.extract_tarball`
(`stdlib/Tar/src/extract.jl:1,496-499`). -/
inductive PathInfo where
  | symlink (target : String)
  | file (size : Nat)
  | directory
  deriving Repr, DecidableEq

/-- Outcome of bounded-depth evaluation of `Tar.link_target`: `.done res` means the call
returned `res` within the given recursion budget; `.diverged` means it made another nested
recursive call to `link_target` after exhausting the budget. -/
inductive LinkResult where
  | done (res : Option String)
  | diverged
  deriving Repr, DecidableEq

def lookupPath (paths : List (String × PathInfo)) (key : String) : Option PathInfo :=
  match paths with
  | [] => none
  | (k, v) :: rest => if k == key then some v else lookupPath rest key

/-- Split a non-empty ASCII path on runs of one or more `'/'` (matching `split(s, r"/+")`). -/
def splitSlashes (s : String) : List String :=
  let rec go (cs : List Char) (cur : List Char) (inSlash : Bool) : List String :=
    match cs with
    | [] => [String.ofList cur.reverse]
    | c :: rest =>
      if c == '/' then
        if inSlash then go rest cur true
        else String.ofList cur.reverse :: go rest [] true
      else
        go rest (c :: cur) false
  go s.toList [] false

def joinSlash : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "/" ++ joinSlash xs

def dropLast : List String → List String
  | [] => []
  | [_] => []
  | x :: xs => x :: dropLast xs

/--
Julia source: stdlib/Tar/src/extract.jl:208-245 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
# resolve symlink target or nothing if not valid
function link_target(
    paths::Dict{String, PathInfo},
    path::AbstractString,
    link::AbstractString,
)
    first(link) == '/' && return
    path_parts = split(path, r"/+")
    link_parts = split(link, r"/+")
    pop!(path_parts)
    part = nothing # remember the last part
    while !isempty(link_parts)
        part = popfirst!(link_parts)
        part in ("", ".") && continue
        if part == ".."
            isempty(path_parts) && return
            pop!(path_parts)
        else
            push!(path_parts, part)
            prefix = join(path_parts, '/')
            prefix in keys(paths) || return
            isempty(link_parts) && break
            what = paths[prefix]
            if what isa AbstractString
                what = convert(String, what)::String
                prefix = link_target(paths, prefix, what)
                prefix === nothing && return
                path_parts = split(prefix, '/')
            end
        end
    end
    isempty(path_parts) && return
    target = join(path_parts, '/')
    # if link ends in `/` or `.` target must be a directory
    part in ("", ".") && paths[target] !== :directory && return
    # can't copy a circular link to a prefix of itself
    (path == target || startswith(path, "$target/")) && return
    return target
end
```
Inner `while !isempty(link_parts)` loop of `Tar.link_target`, structurally recursive on
`linkParts`, delegating recursive `link_target(paths, prefix, what)` calls to `recCall`. -/
def linkTargetLoop (paths : List (String × PathInfo)) (path : String)
    (recCall : String → String → LinkResult)
    (pathParts : List String) : List String → Option String → LinkResult
  | [], lastPart =>
    if pathParts.isEmpty then .done none
    else
      let target := joinSlash pathParts
      if (lastPart == some "" || lastPart == some ".") &&
          lookupPath paths target != some .directory then
        .done none
      else if path == target || path.startsWith (target ++ "/") then
        .done none
      else
        .done (some target)
  | part :: rest, _ =>
    if part == "" || part == "." then
      linkTargetLoop paths path recCall pathParts rest (some part)
    else if part == ".." then
      if pathParts.isEmpty then .done none
      else linkTargetLoop paths path recCall (dropLast pathParts) rest (some part)
    else
      let pathParts' := pathParts ++ [part]
      let prefixStr := joinSlash pathParts'
      match lookupPath paths prefixStr with
      | none => .done none
      | some what =>
        if rest.isEmpty then
          -- `isempty(link_parts) && break`
          let target := prefixStr
          if path == target || path.startsWith (target ++ "/") then
            .done none
          else
            .done (some target)
        else
          match what with
          | .symlink targetLink =>
            match recCall prefixStr targetLink with
            | .diverged => .diverged
            | .done none => .done none
            | .done (some resolved) =>
              linkTargetLoop paths path recCall (splitSlashes resolved) rest (some part)
          | _ => linkTargetLoop paths path recCall pathParts' rest (some part)

/-- Faithful fuel-indexed model of `Tar.link_target`. `fuel` counts the permitted recursive
calls to `link_target` at line 232 (`prefix = link_target(paths, prefix, what)`). -/
def linkTargetFuel : Nat → List (String × PathInfo) → String → String → LinkResult
  | fuel, paths, path, link =>
    match link.toList with
    | [] => .done none
    | c :: _ =>
      if c == '/' then .done none
      else
        let pathParts0 := dropLast (splitSlashes path)
        let linkParts0 := splitSlashes link
        let recCall : String → String → LinkResult :=
          match fuel with
          | 0 => fun _ _ => .diverged
          | fuel' + 1 => linkTargetFuel fuel' paths
        linkTargetLoop paths path recCall pathParts0 linkParts0 none

/-- Public-API contract (`stdlib/Tar/src/Tar.jl:227-231`):
"Symlinks which are in any way cyclic will also not be copied and will instead be skipped."
In particular, `link_target` must terminate on every finite archive path table `paths` and
valid symlink `(path, link)` rather than entering unbounded recursion. -/
def LinkTargetTerminates : Prop :=
  ∀ (paths : List (String × PathInfo)) (path link : String),
    (path, .symlink link) ∈ paths →
    ∃ fuel res, linkTargetFuel fuel paths path link = .done res

/-- Reasonable-input tier: path table size and path/link lengths satisfy `ReasonableInt`. -/
def LinkTargetTerminatesReasonable : Prop :=
  ∀ (paths : List (String × PathInfo)) (path link : String),
    ReasonableInt (paths.length : Int) →
    ReasonableInt (path.length : Int) →
    ReasonableInt (link.length : Int) →
    (∀ e ∈ paths, ReasonableInt (e.1.length : Int)) →
    (path, .symlink link) ∈ paths →
    ∃ fuel res, linkTargetFuel fuel paths path link = .done res

theorem LinkTargetTerminatesReasonable_weaken :
    LinkTargetTerminates → LinkTargetTerminatesReasonable := by
  intro h paths path link _ _ _ _ hmem
  exact h paths path link hmem

/-- Concrete everyday witness: a single-entry archive containing symlink `a -> a/b`. -/
def cyclicPaths : List (String × PathInfo) := [("a", .symlink "a/b")]

theorem witness_split_a : splitSlashes "a" = ["a"] := by decide +kernel
theorem witness_split_ab : splitSlashes "a/b" = ["a", "b"] := by decide +kernel

theorem linkTargetLoop_cyclic_step (f : String → String → LinkResult) :
    linkTargetLoop cyclicPaths "a" f (dropLast (splitSlashes "a")) (splitSlashes "a/b") none =
      match f "a" "a/b" with
      | .diverged => .diverged
      | .done none => .done none
      | .done (some resolved) =>
        linkTargetLoop cyclicPaths "a" f (splitSlashes resolved) ["b"] (some "a") := by
  rw [witness_split_a, witness_split_ab]
  rfl

/-- For every finite recursion budget `fuel`, `linkTargetFuel fuel cyclicPaths "a" "a/b"`
diverges (recursing identically into `linkTargetFuel (fuel - 1) cyclicPaths "a" "a/b"`). -/
theorem witness_cyclic_diverges :
    ∀ fuel : Nat, linkTargetFuel fuel cyclicPaths "a" "a/b" = .diverged := by
  intro fuel
  induction fuel with
  | zero => decide +kernel
  | succ k ih =>
    have hstep : linkTargetFuel (k + 1) cyclicPaths "a" "a/b" =
        match linkTargetFuel k cyclicPaths "a" "a/b" with
        | .diverged => .diverged
        | .done none => .done none
        | .done (some resolved) =>
          linkTargetLoop cyclicPaths "a" (linkTargetFuel k cyclicPaths)
            (splitSlashes resolved) ["b"] (some "a") :=
      linkTargetLoop_cyclic_step (linkTargetFuel k cyclicPaths)
    rw [hstep, ih]

theorem LinkTargetTerminates_refuted : ¬ LinkTargetTerminates := by
  intro h
  obtain ⟨fuel, res, hdone⟩ := h cyclicPaths "a" "a/b" (by simp [cyclicPaths])
  rw [witness_cyclic_diverges fuel] at hdone
  cases hdone

theorem LinkTargetTerminatesReasonable_refuted : ¬ LinkTargetTerminatesReasonable := by
  intro h
  have hall : ∀ e ∈ cyclicPaths, ReasonableInt (e.1.length : Int) := by
    intro e he
    simp only [cyclicPaths, List.mem_singleton] at he
    subst e
    decide
  obtain ⟨fuel, res, hdone⟩ := h cyclicPaths "a" "a/b"
    (by decide) (by decide) (by decide) hall (by simp [cyclicPaths])
  rw [witness_cyclic_diverges fuel] at hdone
  cases hdone

end TarCyclicSymlinkRecursion

/-! ## Bug 4: `Printf` `%p` (`plength(::Spec{Pointer}, x)`) under-allocates buffer for `%+p`/`% p`
(causing `@inbounds` out-of-bounds heap writes and uninitialized memory leakage) and for narrow
integers (`UInt8`/`Int8`/`UInt16`/`Int16`/`Bool`, throwing `BoundsError`) -/

namespace PrintfPointerPlengthOOB

/-- Format flags and width of a `Printf.Spec{Val{'p'}}` (`stdlib/Printf/src/Printf.jl:33-43`). -/
structure PtrSpec where
  leftalign : Bool := false
  plus : Bool := false
  space : Bool := false
  zero : Bool := false
  hash : Bool := false
  width : Int := 0
  deriving Repr, DecidableEq

/-- Value passed to `%p`: its `sizeof(x)` in bytes and converted `UInt64(x)` value. -/
structure PtrArg where
  byteSize : Nat
  val : UInt64
  deriving Repr, DecidableEq

/-- Outcome of writing pointer conversion into a buffer allocated by `plength`. -/
inductive FmtOutcome where
  | ok (written : Nat)
  | boundsErr (idx bufLen : Int)
  | inboundsOob (idx bufLen : Int)
  deriving Repr, DecidableEq

def FmtOutcome.isOk : FmtOutcome → Bool
  | .ok _ => true
  | _ => false

/-- Number of base-16 digits of a `UInt64`, with `pad = 1` (`ndigits(x, base=16, pad=1)`). -/
def ndigitsHexU64 (x : UInt64) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, _ => 1
    | fuel + 1, n => if n < 16 then 1 else 1 + go fuel (n / 16)
  go 16 x.toNat

/--
Julia source: stdlib/Printf/src/Printf.jl:880 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
plength(f::Spec{Pointer}, x) = max(f.width, 2 * sizeof(x) + 2)
```
Exact model of `Printf.plength(::Spec{Pointer}, x)`. -/
def plengthPointer (s : PtrSpec) (arg : PtrArg) : Int :=
  max s.width (2 * (arg.byteSize : Int) + 2)

/--
Julia source: stdlib/Printf/src/Printf.jl:62-63,681 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
ptrfmt(s::Spec{T}, x) where {T} =
    Spec{Val{'x'}}(s.leftalign, s.plus, s.space, s.zero, true, s.width, sizeof(x) == 8 ? 16 : 8, s.dynamic_width, s.dynamic_precision)
...
fmt(buf, pos, arg, spec::Spec{Pointer}) = fmt(buf, pos, UInt64(arg), ptrfmt(spec, arg))
```
Exact precision chosen by `ptrfmt(spec, arg)`. -/
def ptrfmtPrec (arg : PtrArg) : Int :=
  if arg.byteSize == 8 then 16 else 8

/-- Write `count` checked bytes starting at 1-based `pos` into a buffer of length `bufLen`. -/
def writeChecked (bufLen pos count : Int) : Except FmtOutcome Int :=
  if count ≤ 0 then .ok pos
  else if pos < 1 then .error (.boundsErr pos bufLen)
  else if pos + count - 1 > bufLen then .error (.boundsErr (max pos (bufLen + 1)) bufLen)
  else .ok (pos + count)

/-- Write `n` hex digits via `@inbounds buf[pos + i - 1] = ...` (`Printf.jl:440-453`):
when `pos + n - 1 > bufLen`, this performs an out-of-bounds heap write past `buf`. -/
def writeInboundsDigits (bufLen pos : Int) (n : Nat) : Except FmtOutcome Int :=
  if n == 0 then .ok pos
  else
    let hi := pos + (n : Int) - 1
    if pos < 1 || hi > bufLen then .error (.inboundsOob hi bufLen)
    else .ok (pos + (n : Int))

/--
Julia source: stdlib/Printf/src/Printf.jl:386-462,945-950 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function fmt(buf, pos, arg, spec::Spec{T}) where {T <: Ints}
    leftalign, plus, space, zero, hash, width, prec =
        spec.leftalign, spec.plus, spec.space, spec.zero, spec.hash, spec.width, spec.precision
    bs = base(T)
    arg2 = toint(arg)
    n = i = ndigits(arg2, base=bs, pad=1)
    neg = arg2 < 0
    x = arg2 isa Base.BitSigned ? unsigned(abs(arg2)) : abs(arg2)
    arglen = n + (neg || (plus | space)) +
        (T == Val{'o'} && hash ? 1 : 0) +
        (T == Val{'x'} && hash ? 2 : 0) + (T == Val{'X'} && hash ? 2 : 0)
    arglen2 = arglen < width && prec > 0 ? arglen + min(max(0, prec - n), width - arglen) : arglen
    if !leftalign && !zero && arglen2 < width
        for _ = 1:(width - arglen2)
            buf[pos] = UInt8(' ')
            pos += 1
        end
    end
    if neg
        buf[pos] = UInt8('-'); pos += 1
    elseif plus # plus overrides space
        buf[pos] = UInt8('+'); pos += 1
    elseif space
        buf[pos] = UInt8(' '); pos += 1
    end
    ...
    elseif T == Val{'x'} && hash
        buf[pos] = UInt8('0')
        buf[pos + 1] = UInt8('x')
        pos += 2
    ...
    if zero && arglen2 < width
        for _ = 1:(width - arglen2)
            buf[pos] = UInt8('0')
            pos += 1
        end
    elseif n < prec
        for _ = 1:(prec - n)
            buf[pos] = UInt8('0')
            pos += 1
        end
    elseif arglen < arglen2
        for _ = 1:(arglen2 - arglen)
            buf[pos] = UInt8('0')
            pos += 1
        end
    end
    while i > 0
        @inbounds buf[pos + i - 1] = ...
        ...
        i -= 1
    end
    pos += n
    if leftalign && arglen2 < width
        for _ = 1:(width - arglen2)
            buf[pos] = UInt8(' ')
            pos += 1
        end
    end
    return pos
end
```
Faithful model of `Printf.format(Format("%...p"), arg)` checking every checked and `@inbounds`
buffer store against `bufLen = plength(spec, arg)`. -/
def formatPointerChecked (s : PtrSpec) (arg : PtrArg) : FmtOutcome :=
  let bufLen := plengthPointer s arg
  let prec := ptrfmtPrec arg
  let n : Nat := ndigitsHexU64 arg.val
  let nInt : Int := n
  let width := s.width
  let hasSign : Int := if s.plus || s.space then 1 else 0
  let arglen : Int := nInt + hasSign + 2 -- `T == Val{'x'}` and `hash == true` from `ptrfmt`
  let arglen2 : Int :=
    if arglen < width && prec > 0 then
      arglen + min (max 0 (prec - nInt)) (width - arglen)
    else
      arglen
  let step : Except FmtOutcome Int := do
    let mut pos : Int := 1
    if !s.leftalign && !s.zero && arglen2 < width then
      pos ← writeChecked bufLen pos (width - arglen2)
    if s.plus || s.space then
      pos ← writeChecked bufLen pos 1
    -- `0x` prefix (`buf[pos] = '0'; buf[pos+1] = 'x'; pos += 2`)
    pos ← writeChecked bufLen pos 2
    if s.zero && arglen2 < width then
      pos ← writeChecked bufLen pos (width - arglen2)
    else if nInt < prec then
      pos ← writeChecked bufLen pos (prec - nInt)
    else if arglen < arglen2 then
      pos ← writeChecked bufLen pos (arglen2 - arglen)
    -- `@inbounds` hex digit writes (`Printf.jl:440-453`)
    pos ← writeInboundsDigits bufLen pos n
    if s.leftalign && arglen2 < width then
      pos ← writeChecked bufLen pos (width - arglen2)
    pure pos
  match step with
  | .error e => e
  | .ok pos => .ok (pos - 1).toNat

/-- Public-API memory-safety & totality contract (`stdlib/Printf/src/Printf.jl:62-63,681,880,945-950`):
every valid `%p` format specification and pointer/integer argument with `sizeof ∈ {1, 2, 4, 8}`
must fit within the buffer reserved by `plength`, performing neither `BoundsError` nor
`@inbounds` out-of-bounds heap writes. -/
def PrintfPointerInBounds : Prop :=
  ∀ (s : PtrSpec) (arg : PtrArg),
    0 ≤ s.width →
    (arg.byteSize = 1 ∨ arg.byteSize = 2 ∨ arg.byteSize = 4 ∨ arg.byteSize = 8) →
    (formatPointerChecked s arg).isOk = true

/-- Reasonable-input tier: width, byte size, and pointer value satisfy `ReasonableInt`. -/
def PrintfPointerInBoundsReasonable : Prop :=
  ∀ (s : PtrSpec) (arg : PtrArg),
    ReasonableInt s.width →
    ReasonableInt (arg.byteSize : Int) →
    ReasonableInt (arg.val.toNat : Int) →
    0 ≤ s.width →
    (arg.byteSize = 1 ∨ arg.byteSize = 2 ∨ arg.byteSize = 4 ∨ arg.byteSize = 8) →
    (formatPointerChecked s arg).isOk = true

theorem PrintfPointerInBoundsReasonable_weaken :
    PrintfPointerInBounds → PrintfPointerInBoundsReasonable := by
  intro h s arg _ _ _ hw hsize
  exact h s arg hw hsize

/-- Concrete P0 witness 1: `Printf.@sprintf("%+p", Ptr{Nothing}(0x1234))` reserves 18 bytes
but writes byte 19 via `@inbounds` past the end of `buf`. -/
def witnessPlusPtrSpec : PtrSpec := { plus := true, width := 0 }
def witnessPtr1234 : PtrArg := ⟨8, 0x1234⟩

theorem witness_plus_ptr_inbounds_oob :
    formatPointerChecked witnessPlusPtrSpec witnessPtr1234 = .inboundsOob 19 18 := by
  decide +kernel

/-- Concrete P1 witness 2: `Printf.@sprintf("%p", UInt8(1))` reserves 4 bytes while `ptrfmt`
formats 8 hex digits + `"0x"` (10 bytes), throwing `BoundsError` at index 5. -/
def witnessPlainPtrSpec : PtrSpec := { width := 0 }
def witnessUInt8One : PtrArg := ⟨1, 1⟩

theorem witness_uint8_ptr_bounds_err :
    formatPointerChecked witnessPlainPtrSpec witnessUInt8One = .boundsErr 5 4 := by
  decide +kernel

theorem PrintfPointerInBounds_refuted : ¬ PrintfPointerInBounds := by
  intro h
  have bad := h witnessPlusPtrSpec witnessPtr1234 (by decide) (Or.inr (Or.inr (Or.inr rfl)))
  rw [witness_plus_ptr_inbounds_oob] at bad
  cases bad

theorem PrintfPointerInBoundsReasonable_refuted : ¬ PrintfPointerInBoundsReasonable := by
  intro h
  have bad := h witnessPlusPtrSpec witnessPtr1234
    (by decide) (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inr rfl)))
  rw [witness_plus_ptr_inbounds_oob] at bad
  cases bad

end PrintfPointerPlengthOOB

/-! ## Bug 5: `Printf.@sprintf("%s", s)` crashes with `ArgumentError: Source type for reinterpret
must be isbits` on every `AnnotatedString` (including `styled"..."` and `SubString{AnnotatedString}`) -/

namespace PrintfStringAnnotatedCrash

/-- Character value yielded by iterating an `AbstractString`: `Char` has `isBits32 = true`
(32-bit `isbits` type accepted by `reinterpret(UInt32, c)`), whereas `AnnotatedChar{Char}`
holds `annotations::Vector{Annotation}` so `isBits32 = false`. -/
structure CharVal where
  byte : UInt8
  width : Nat
  isBits32 : Bool
  deriving Repr, DecidableEq

/-- `AbstractString` input to `Printf.fmt(::Spec{<:Strings})`:
either a plain `String` (iterating `Char`, `isBits32 = true`) or an `AnnotatedString{String}`
(iterating `AnnotatedChar{Char}`, `isBits32 = false`). -/
inductive StrArg where
  | plain (bytes : List UInt8)
  | annotated (bytes : List UInt8)
  deriving Repr, DecidableEq

def StrArg.bytes : StrArg → List UInt8
  | .plain bs => bs
  | .annotated bs => bs

def StrArg.isAscii (s : StrArg) : Prop :=
  ∀ b ∈ s.bytes, b.toNat < 128

/-- `Base.string(s::AbstractString) = s` returns an `AnnotatedString` unchanged, so `for c in str`
yields `AnnotatedChar` values (`isBits32 = false`), whereas for `String` it yields `Char`
(`isBits32 = true`) (`base/strings/basic.jl`, `base/strings/annotated.jl:95-98,155-156`). -/
def iterateStrArg : StrArg → List CharVal
  | .plain bs => bs.map (fun b => ⟨b, 1, true⟩)
  | .annotated bs => bs.map (fun b => ⟨b, 1, false⟩)

/--
Julia source: stdlib/Printf/src/Printf.jl:286-294 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
@inline function writechar(buf, pos, c)
    u = bswap(reinterpret(UInt32, c))
    while true
        buf[pos] = u % UInt8
        pos += 1
        (u >>= 8) == 0 && break
    end
    return pos
end
```
Faithful model of `Printf.writechar` on ASCII `AbstractChar` values: `reinterpret(UInt32, c)`
throws `ArgumentError("Source type for `reinterpret` must be isbits")` whenever `!c.isBits32`. -/
def writecharModel (c : CharVal) : Jl (List UInt8) :=
  if !c.isBits32 then
    .error (.argumentError "Source type for `reinterpret` must be isbits")
  else
    .ok [c.byte]

/--
Julia source: stdlib/Printf/src/Printf.jl:339-377 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function fmt(buf, pos, arg, spec::Spec{T}) where {T <: Strings}
    leftalign, hash, width, prec = spec.leftalign, spec.hash, spec.width, spec.precision
    str = string(arg)
    slen = textwidth(str)::Int + (hash ? arg isa AbstractString ? 2 : 1 : 0)
    op = p = prec == -1 ? slen : min(slen, prec)
    if !leftalign && width > p
        for _ = 1:(width - p)
            buf[pos] = UInt8(' ')
            pos += 1
        end
    end
    if hash
        ...
    end
    for c in str
        p -= textwidth(c)
        p < 0 && break
        pos = writechar(buf, pos, c)
    end
    ...
    return pos
end
```
Faithful model of the `%s` character emission loop (`hash = false`) in `Printf.fmt(::Spec{<:Strings})`. -/
def fmtStringLoop (p : Int) : List CharVal → Jl (List UInt8)
  | [] => .ok []
  | c :: rest =>
    let p' := p - (c.width : Int)
    if p' < 0 then .ok []
    else do
      let bs ← writecharModel c
      let tail ← fmtStringLoop p' rest
      pure (bs ++ tail)

def fmtPlainPercentS (arg : StrArg) (width prec : Int) : Jl (List UInt8) := do
  let cs := iterateStrArg arg
  let slen : Int := cs.length
  let op : Int := if prec == -1 then slen else min slen prec
  let pad : List UInt8 := if width > op then List.replicate (width - op).toNat 32 else []
  let body ← fmtStringLoop op cs
  pure (pad ++ body)

/-- Public-API contract (`stdlib/Printf/src/Printf.jl:339-377`, `base/strings/annotated.jl`):
`Printf.format(Format("%s"), s)` must succeed on every valid ASCII `AbstractString` `s`
(including `Base.AnnotatedString` / `StyledStrings.@styled_str`), formatting its text rather
than throwing `ArgumentError` in `reinterpret`. -/
def PrintfPercentSAcceptsAbstractString : Prop :=
  ∀ (arg : StrArg) (width prec : Int),
    arg.isAscii →
    0 ≤ width →
    -1 ≤ prec →
    ∃ out, fmtPlainPercentS arg width prec = .ok out

/-- Reasonable-input tier: byte length, byte values, width, and precision satisfy `ReasonableInt`. -/
def PrintfPercentSAcceptsAbstractStringReasonable : Prop :=
  ∀ (arg : StrArg) (width prec : Int),
    ReasonableInt (arg.bytes.length : Int) →
    (∀ b ∈ arg.bytes, ReasonableInt (b.toNat : Int)) →
    ReasonableInt width →
    ReasonableInt prec →
    arg.isAscii →
    0 ≤ width →
    -1 ≤ prec →
    ∃ out, fmtPlainPercentS arg width prec = .ok out

theorem PrintfPercentSAcceptsAbstractStringReasonable_weaken :
    PrintfPercentSAcceptsAbstractString → PrintfPercentSAcceptsAbstractStringReasonable := by
  intro h arg width prec _ _ _ _ hascii hw hp
  exact h arg width prec hascii hw hp

/-- Concrete everyday witness: `Printf.@sprintf("%s", Base.AnnotatedString("hello"))`. -/
def witnessAnnotatedHello : StrArg := .annotated [104, 101, 108, 108, 111]

theorem witness_annotated_throws_reinterpret :
    fmtPlainPercentS witnessAnnotatedHello 0 (-1) =
      .error (.argumentError "Source type for `reinterpret` must be isbits") := by
  decide +kernel

theorem PrintfPercentSAcceptsAbstractString_refuted :
    ¬ PrintfPercentSAcceptsAbstractString := by
  intro h
  have hascii : witnessAnnotatedHello.isAscii := by
    intro b hb
    simp only [witnessAnnotatedHello, StrArg.bytes, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨out, hout⟩ := h witnessAnnotatedHello 0 (-1) hascii (by decide) (by decide)
  rw [witness_annotated_throws_reinterpret] at hout
  cases hout

theorem PrintfPercentSAcceptsAbstractStringReasonable_refuted :
    ¬ PrintfPercentSAcceptsAbstractStringReasonable := by
  intro h
  have hbytes : ∀ b ∈ witnessAnnotatedHello.bytes, ReasonableInt (b.toNat : Int) := by
    intro b hb
    simp only [witnessAnnotatedHello, StrArg.bytes, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  have hascii : witnessAnnotatedHello.isAscii := by
    intro b hb
    simp only [witnessAnnotatedHello, StrArg.bytes, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨out, hout⟩ := h witnessAnnotatedHello 0 (-1)
    (by decide) hbytes (by decide) (by decide) hascii (by decide) (by decide)
  rw [witness_annotated_throws_reinterpret] at hout
  cases hout

end PrintfStringAnnotatedCrash

/-! ## Bug 6: `Tar.read_tarball` leaves stale file entries in `paths` when a nested entry
implicitly overwrites a prior file with a directory, causing internal `TypeError` crashes in
`Tar.tree_hash` and `Tar.rewrite` (and bypassing the hardlink-to-directory check in `Tar.extract`) -/

namespace TarHardlinkImplicitDirOverwrite

inductive EntryKind where
  | file
  | directory
  | hardlink
  deriving Repr, DecidableEq

structure TarHdr where
  path : String
  kind : EntryKind
  size : Nat
  link : String
  deriving Repr, DecidableEq

/-- `paths::Dict{String, PathInfo}` entry recorded in `Tar.read_tarball` (`extract.jl:496-499`). -/
inductive PathRec where
  | file (size : Nat)
  | directory
  deriving Repr, DecidableEq

/-- Tree node mirrored from `GitTree`/`GitLeaf` (`extract.jl:3-10`) and
`RewriteTree`/`RewriteEntry` (`create.jl:1-8`). -/
inductive TreeNode where
  | leaf (size : Nat)
  | dir (children : List (String × TreeNode))
  deriving Repr

/-- Outcome of running `Tar.tree_hash` / `Tar.rewrite` over an archive's headers:
- `.ok`: succeeded cleanly
- `.rejected`: cleanly rejected by `read_tarball`'s hardlink validation (`error(...)`)
- `.typeError`: passed validation and crashed on `(linked::GitLeaf)` / `(linked::RewriteEntry)` -/
inductive TarOutcome where
  | ok
  | rejected
  | typeError
  deriving Repr, DecidableEq

def splitParts (s : String) : List String :=
  (TarCyclicSymlinkRecursion.splitSlashes s).filter (fun p => p != "" && p != ".")

def joinParts : List String → String := TarCyclicSymlinkRecursion.joinSlash

def setAssoc {α : Type} (k : String) (v : α) : List (String × α) → List (String × α)
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: setAssoc k v rest

def getAssoc {α : Type} (k : String) : List (String × α) → Option α
  | [] => none
  | (k', v') :: rest => if k' == k then some v' else getAssoc k rest

/-- Insert `leafOrDir` at `parts` in `tree`, promoting any non-directory intermediate node
along `parts` to an empty directory (`extract.jl:260-266`, `create.jl:66-72`). -/
def insertTree (parts : List String) (val : TreeNode) (node : TreeNode) : TreeNode :=
  match parts with
  | [] => node
  | [name] =>
    match node with
    | .dir cs =>
      match val, getAssoc name cs with
      | .dir _, some (.dir _) => .dir cs
      | _, _ => .dir (setAssoc name val cs)
    | .leaf _ => .dir [(name, val)]
  | part :: rest =>
    match node with
    | .dir cs =>
      let child := match getAssoc part cs with
        | some (.dir sub) => .dir sub
        | _ => .dir []
      .dir (setAssoc part (insertTree rest val child) cs)
    | .leaf _ =>
      .dir [(part, insertTree rest val (.dir []))]

/-- Look up a path `parts` in `tree` (`extract.jl:279-282`, `create.jl:74-77`). -/
def lookupTree : List String → TreeNode → Option TreeNode
  | [], node => some node
  | part :: rest, .dir cs =>
    match getAssoc part cs with
    | some child => lookupTree rest child
    | none => none
  | _ :: _, .leaf _ => none

/--
Julia source: stdlib/Tar/src/extract.jl:255-291,467-500 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        # check that hardlinks refer to already-seen files
        if err === nothing && hdr.type == :hardlink
            link_parts = filter!(split(hdr.link, '/')) do part
                !isempty(part) && part != "."
            end
            link = join(link_parts, '/')
            ...
            what = get(paths, link, Symbol("non-existent"))
            if what isa Int64 # plain file
                hdr′ = Header(hdr′, size=what)
            else
                err = "Tarball contains hardlink with $what target: ..."
            end
        end
        ...
        paths[path] =
            hdr.type == :symlink ? hdr.link :
            hdr.type == :file    ? hdr.size :
            hdr.type
```
and callback (`extract.jl:260-284`, mirrored identically in `create.jl:66-85`):
```julia
        for part in parts
            child = get(node.children, part, nothing)
            if !(child isa GitTree)
                child = node.children[part] = GitTree()
            end
            node = child
        end
        ...
        elseif hdr.type == :hardlink
            linked = tree
            for part in split(hdr.link, '/')
                linked = linked.children[part]
            end
            hash = (linked::GitLeaf).hash
```
Faithful model of `read_tarball` + `git_tree_hash` / `rewrite_tarball` tree updates and
hardlink resolution. Notice `paths` only updates `paths[path]` and never clears or converts
ancestor file entries overwritten as directories by `parts`. -/
def processTarLoop (paths : List (String × PathRec)) (tree : TreeNode) : List TarHdr → TarOutcome
  | [] => .ok
  | hdr :: rest =>
    let parts := splitParts hdr.path
    let path := joinParts parts
    match hdr.kind with
    | .file =>
      let paths' := setAssoc path (.file hdr.size) paths
      let tree' := if parts.isEmpty then tree else insertTree parts (.leaf hdr.size) tree
      processTarLoop paths' tree' rest
    | .directory =>
      let paths' := setAssoc path .directory paths
      let tree' := if parts.isEmpty then tree else insertTree parts (.dir []) tree
      processTarLoop paths' tree' rest
    | .hardlink =>
      let linkParts := splitParts hdr.link
      let link := joinParts linkParts
      match getAssoc link paths with
      | some (.file _) =>
        -- Passed `read_tarball`'s check; now callback runs `(linked::GitLeaf)` / `(linked::RewriteEntry)`.
        let paths' := setAssoc path .directory paths -- `hdr.type == :hardlink` (non-file)
        if parts.isEmpty then
          processTarLoop paths' tree rest
        else
          match lookupTree linkParts tree with
          | some (.leaf sz) =>
            let tree' := insertTree parts (.leaf sz) tree
            processTarLoop paths' tree' rest
          | some (.dir _) => .typeError
          | none => .typeError
      | _ => .rejected

def runTarTreeHash (entries : List TarHdr) : TarOutcome :=
  processTarLoop [] (.dir []) entries

/-- Public-API contract (`stdlib/Tar/src/Tar.jl:292-296,351-368`, `stdlib/Tar/src/extract.jl:466-486`):
`Tar.tree_hash` and `Tar.rewrite` must either process a valid archive cleanly (`.ok`) or
reject an invalid hardlink target via `read_tarball`'s validation (`.rejected`); they must
never bypass validation and crash with an internal `TypeError` (`expected GitLeaf, got GitTree`
/ `expected RewriteEntry, got RewriteTree`). -/
def TarTreeHashNoTypeError : Prop :=
  ∀ (entries : List TarHdr), runTarTreeHash entries ≠ .typeError

/-- Reasonable-input tier: entry count and every path/link length and size satisfy `ReasonableInt`. -/
def TarTreeHashNoTypeErrorReasonable : Prop :=
  ∀ (entries : List TarHdr),
    ReasonableInt (entries.length : Int) →
    (∀ e ∈ entries,
      ReasonableInt (e.path.length : Int) ∧
      ReasonableInt (e.link.length : Int) ∧
      ReasonableInt (e.size : Int)) →
    runTarTreeHash entries ≠ .typeError

theorem TarTreeHashNoTypeErrorReasonable_weaken :
    TarTreeHashNoTypeError → TarTreeHashNoTypeErrorReasonable := by
  intro h entries _ _
  exact h entries

/-- Concrete 3-entry witness: file `"a"`, nested file `"a/c"`, hardlink `"b" -> "a"`. -/
def witnessImplicitDirHardlink : List TarHdr :=
  [ ⟨"a", .file, 5, ""⟩,
    ⟨"a/c", .file, 5, ""⟩,
    ⟨"b", .hardlink, 0, "a"⟩ ]

theorem witness_implicit_dir_typeError :
    runTarTreeHash witnessImplicitDirHardlink = .typeError := by
  decide +kernel

theorem TarTreeHashNoTypeError_refuted : ¬ TarTreeHashNoTypeError := by
  intro h
  exact h witnessImplicitDirHardlink witness_implicit_dir_typeError

theorem TarTreeHashNoTypeErrorReasonable_refuted : ¬ TarTreeHashNoTypeErrorReasonable := by
  intro h
  have hall : ∀ e ∈ witnessImplicitDirHardlink,
      ReasonableInt (e.path.length : Int) ∧
      ReasonableInt (e.link.length : Int) ∧
      ReasonableInt (e.size : Int) := by
    intro e he
    simp only [witnessImplicitDirHardlink, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  exact h witnessImplicitDirHardlink (by decide) hall witness_implicit_dir_typeError

end TarHardlinkImplicitDirOverwrite

end JuliaLean.Proofs.Bugs.StylingTarPrintf
