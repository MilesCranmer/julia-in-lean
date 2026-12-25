import JuliaLean.base.strings.io
import JuliaLean.Proofs.base.intfuncs
import JuliaLean.Proofs.base.char
import JuliaLean.Proofs.base.int
import JuliaLean.Proofs.base.range
import JuliaLean.Registry.Types
import JuliaLean.Reasonable
import JuliaLean.Proofs.base.strings.io.EscapeRoundtripHelpersEncode

/-!
# Properties of `base/strings/io.jl`

These statements specify observable text, byte writes, string transformations, and stream views.
Streams are the installed `show.jl` interface; `RecM` below is a stream that records its writes
and its lock depth, and `IOBuffer` results are read back through the installed buffer model.
A string type is any `basic.StringOps`; `IterYields` states what its own `iterate` methods
return.
-/

namespace JuliaLean.Proofs.base.strings.io

open JuliaLean JuliaLean.base JuliaLean.base.show JuliaLean.base.strings.io JuliaLean.Registry

/-! ## A recording stream -/

/-- The observable state of a stream: the bytes written so far and the lock depth. -/
structure Rec where
  bytes : List UInt8 := []
  depth : Int := 0

abbrev RecM (E : Type) := EStateM (Error (StrIOError E)) Rec

instance {E : Type} : MonadExceptOf ShowError (RecM E) where
  throw error := fun state => .error (.display error) state
  tryCatch action handler := fun state =>
    match action state with
    | .error (.display error) state => handler error state
    | r => r

instance {E : Type} : MonadExceptOf (StrIOError E) (RecM E) where
  throw error := fun state => .error (.callback error) state
  tryCatch action handler := fun state =>
    match action state with
    | .error (.callback error) state => handler error state
    | r => r

/-- A stream type whose `write` appends the bytes, whose `lock`/`unlock` count the lock depth,
with no properties of its own. -/
def recPrims {E V : Type} (displaySize : JInt64 × JInt64) : IOPrims (RecM E) Unit V where
  write := fun _ bytes => modify fun r => { r with bytes := r.bytes ++ bytes }
  lock := fun _ => modify fun r => { r with depth := r.depth + 1 }
  unlock := fun _ => modify fun r => { r with depth := r.depth - 1 }
  get := fun _ _ => none
  displaysize := fun _ => pure displaySize

/-- The same stream with `write(io, ::UInt8)` appending the byte and returning `1`. -/
def recCharIO {E V : Type} (displaySize : JInt64 × JInt64) : CharIO (RecM E) Unit V :=
  ⟨recPrims displaySize, fun _ b => do
    modify fun r => { r with bytes := r.bytes ++ [b] }
    pure (JuliaLean.base.int.lit .i64 1)⟩

/-- The same stream with `unsafe_write(io, p, n)` appending the first `n` bytes at `p` and returning
`n` (no `cancel` keyword; the pointer is the byte list it designates, as in the `IOBuffer` world). -/
def recUnsafeWrite {E : Type} : UnsafeWrite (RecM E) Unit (List UInt8) Empty JInt64 where
  plain _ p n := do
    modify fun r => { r with bytes := r.bytes ++ p.take n.val.toNat }
    pure (JInt.wrap .i64 n.val)
  explicit _ p n token := match token with
    | none => do
      modify fun r => { r with bytes := r.bytes ++ p.take n.val.toNat }
      pure (JInt.wrap .i64 n.val)
    | some token => nomatch token
  toInt := JuliaLean.base.int.remT .i64

/-- `act` appends exactly `bytes` and changes nothing else. -/
def Appends {E : Type} (act : RecM E Unit) (bytes : List UInt8) : Prop :=
  ∀ r : Rec, act r = .ok () { r with bytes := r.bytes ++ bytes }

/-- `act` throws `e` without writing. -/
def ThrowsAt {E : Type} (act : RecM E Unit) (e : Error (StrIOError E)) : Prop :=
  ∀ r : Rec, act r = .error e r

/-! ## Iteration of a string with its own methods -/

/-- `iterate(s, i)` from index `i` yields `cs` and then `nothing`. -/
def IterFrom {S R C CU CT E : Type} (ops : JuliaLean.base.strings.basic.StringOps S R C CU CT E)
    (s : S) : JuliaLean.base.strings.basic.Index → List C → Prop
  | i, [] => ops.iterateAt s i = .ok none
  | i, c :: cs => ∃ k, ops.iterateAt s i = .ok (some (c, k)) ∧ IterFrom ops s k cs

/-- `for c in s` yields `cs`, within the string's iteration bound. -/
def IterYields {S R C CU CT E : Type} (ops : JuliaLean.base.strings.basic.StringOps S R C CU CT E)
    (s : S) (cs : List C) : Prop :=
  cs.length ≤ ops.iterationBound s ∧
  match cs with
  | [] => ops.iterateFirst s = .ok none
  | c :: rest => ∃ k, ops.iterateFirst s = .ok (some (c, k)) ∧ IterFrom ops s k rest

/-- An iterator `itr` with `iterate` methods `it` yields `items` and then `nothing`. -/
def IterOpsFrom {I X St : Type} (it : IterOps I X St) (itr : I) : St → List X → Prop
  | st, [] => it.iterateFrom itr st = none
  | st, x :: xs => ∃ st', it.iterateFrom itr st = some (x, st') ∧ IterOpsFrom it itr st' xs

def IterOpsYields {I X St : Type} (it : IterOps I X St) (itr : I) : List X → Prop
  | [] => it.iterate itr = none
  | x :: xs => ∃ st, it.iterate itr = some (x, st) ∧ IterOpsFrom it itr st xs

/-- `R` relates the two lists element by element. -/
def Forall2 {α β : Type} (R : α → β → Prop) (xs : List α) (ys : List β) : Prop :=
  xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, R p.1 p.2

/-! ## Expected outputs -/

def joinBytes (delim : List UInt8) : List (List UInt8) → List UInt8
  | [] => []
  | first :: rest => rest.foldl (fun out item => out ++ delim ++ item) first

def joinBytesLast (delim last : List UInt8) : List (List UInt8) → List UInt8
  | [] => []
  | [x] => x
  | x :: y :: [] => x ++ last ++ y
  | x :: y :: rest => x ++ delim ++ joinBytesLast delim last (y :: rest)

/-- The UTF-8 code units of a character (installed `charUtf8Bytes`). -/
def charBytes (cs : List JChar) : List UInt8 := (cs.map charUtf8Bytes).flatten

/-- The ASCII character with code `n`. -/
def ascii (n : Nat) : JChar := asciiLit n.toUInt32

/-- `string(n, base = 16, pad = width)`: lowercase hexadecimal digits, zero-padded. -/
def hexPad (n width : Nat) : List UInt8 :=
  let digits := (Nat.toDigits 16 n).map fun ch => ch.toNat.toUInt8
  List.replicate (width - digits.length) 0x30 ++ digits

/-- The code point of a well-formed character (installed `codepoint(::Char)`). -/
def codepointOf (c : JChar) : Option Nat :=
  match JuliaLean.base.char.codepointChar c with
  | .ok u => some u.toNat
  | .error _ => none

def isPrint (P : JuliaLean.base.strings.unicode.Utf8proc) (c : JChar) : Prop :=
  JuliaLean.base.strings.unicode.isprint JuliaLean.base.strings.unicode.charOps P c = .ok true

def wellFormed (c : JChar) : Prop :=
  JuliaLean.base.char.isoverlong_Char c = false ∧ JuliaLean.base.char.ismalformedChar c = false

/-- The installed `IOBuffer` of `sprint` with `context = nothing` and a size hint of `0`. -/
def bufferRun {E V Ty R : Type} (displaySize : JInt64 × JInt64) (a : AnyOps V Ty)
    (f : JIO Unit V → Unit → BufferShowM E R) : Except (Error E) JuliaString :=
  sprintIOBuffer (JuliaLean.base.iobuffer.bitsConversions .i64) displaySize a .none
    (JuliaLean.base.iobuffer.i 0) f ()

/-- `print(io, bytes)` on the installed `IOBuffer`. -/
def bufferBytes {E V : Type} (displaySize : JInt64 × JInt64) (bytes : List UInt8) :
    JIO Unit V → BufferShowM E Unit :=
  fun io => printBytes (bufferPrims displaySize) io bytes

/-! ## 1. `print`, `println` -/

/-- `print(io, x)` and `print(io, xs...)` write the shown values in order and leave the lock as
they found it, including when a `show` throws; `println` adds `"\n"`. -/
def PrintLocking : Prop :=
  (∀ {E V X : Type} (ds : JInt64 × JInt64) (showX : JIO Unit V → X → RecM E Unit) (x : X)
      (r r' : Rec),
    showX (.plain ()) x { r with depth := r.depth + 1 } = .ok () r' →
      printValue (recPrims ds) showX (.plain ()) x r = .ok () { r' with depth := r'.depth - 1 }) ∧
  (∀ {E V X : Type} (ds : JInt64 × JInt64) (showX : JIO Unit V → X → RecM E Unit) (x : X)
      (r r' : Rec) (e : Error (StrIOError E)),
    showX (.plain ()) x { r with depth := r.depth + 1 } = .error e r' →
      printValue (recPrims ds) showX (.plain ()) x r = .error e { r' with depth := r'.depth - 1 }) ∧
  (∀ {E V : Type} (ds : JInt64 × JInt64) (xs : List (RecM E Unit)) (bytes : List (List UInt8))
      (r : Rec),
    Forall2 Appends xs bytes →
      printValues (recPrims (V := V) ds) (.plain ()) xs r = .ok () { r with bytes := r.bytes ++ bytes.flatten } ∧
      printlnValues (recPrims (V := V) ds) (.plain ()) xs r =
        .ok () { r with bytes := r.bytes ++ bytes.flatten ++ [10] }) ∧
  (∀ {E V : Type} (ds : JInt64 × JInt64) (pre post : List (RecM E Unit))
      (bytes : List (List UInt8)) (bad : RecM E Unit) (e : Error (StrIOError E)) (r : Rec),
    Forall2 Appends pre bytes → ThrowsAt bad e →
      printValues (recPrims (V := V) ds) (.plain ()) (pre ++ bad :: post) r =
        .error e { r with bytes := r.bytes ++ bytes.flatten })

/-! ## 2. `sprint`, `repr`, `limitrepr` -/

/-- `sprint(f, args...; context, sizehint)` returns exactly what `f` wrote to its `IOBuffer` and
propagates `f`'s exception; `repr` is `sprint(show, x)`; `limitrepr` shows `x` on a stream
whose `:limit` property is `true`. -/
def SprintCapture : Prop :=
  (∀ {E V Ty : Type} (ds : JInt64 × JInt64) (a : AnyOps V Ty) (bytes : List UInt8)
      (hint : JInt64), 0 ≤ hint.val →
    ∃ out, sprintIOBuffer (JuliaLean.base.iobuffer.bitsConversions .i64) ds a .none hint
        (fun io (_ : Unit) => bufferBytes (E := E) ds bytes io) () = .ok out ∧ out.bytes = bytes) ∧
  (∀ {E V Ty R : Type} (ds : JInt64 × JInt64) (a : AnyOps V Ty) (e : E) (hint : JInt64),
    0 ≤ hint.val →
    sprintIOBuffer (JuliaLean.base.iobuffer.bitsConversions .i64) ds a .none hint
        (fun (_ : JIO Unit V) (_ : Unit) => (throwCallback e : BufferShowM E R)) () =
      .error (.callback e)) ∧
  (∀ {E V Ty X : Type} (ds : JInt64 × JInt64) (a : AnyOps V Ty) (showBytes : X → List UInt8)
      (x : X),
    ∃ out, reprIOBuffer (E := E) ds a .none (fun io x => bufferBytes ds (showBytes x) io) x =
      .ok out ∧ out.bytes = showBytes x) ∧
  (∀ {E V Ty X : Type} (ds : JInt64 × JInt64) (a : AnyOps V Ty) (showBytes : X → List UInt8)
      (x : X),
    a.asBool (a.ofBool true) = some true →
    ∃ out, limitrepr (E := E) ds a
        (fun io x => match getIO (bufferPrims (E := E) ds) io "limit" false with
          | .inl v => if a.asBool v = some true then bufferBytes ds (showBytes x) io else pure ()
          | .inr _ => pure ()) x = .ok out ∧ out.bytes = showBytes x)

/-! ## 3. Size hints and string building -/

/-- `string`/`print_to_string` arguments whose `print` method is the given bytes. -/
def PrintsBytes {E V : Type} (ds : JInt64 × JInt64) : StrArg E V → Prop
  | .other print => ∃ bytes, ∀ io, print io = bufferBytes ds bytes io
  | _ => True

/-- The size hint of `sprint` and `print_to_string` changes no output: `sprint` returns the same
for any two non-negative hints, and `print_to_string(xs...)` returns what a `sprint` printing the
same arguments with hint `0` returns. -/
def SizeHintSpec : Prop :=
  (∀ {E V Ty Args R : Type} (ds : JInt64 × JInt64) (a : AnyOps V Ty)
      (f : JIO Unit V → Args → BufferShowM E R) (args : Args) (h₁ h₂ : JInt64),
    0 ≤ h₁.val → 0 ≤ h₂.val →
    sprintIOBuffer (JuliaLean.base.iobuffer.bitsConversions .i64) ds a .none h₁ f args =
      sprintIOBuffer (JuliaLean.base.iobuffer.bitsConversions .i64) ds a .none h₂ f args) ∧
  (∀ {E V Ty : Type} (c : JuliaLean.base.intfuncs.DigitCallees) (ds : JInt64 × JInt64)
      (a : AnyOps V Ty) (xs : List (StrArg E V)) (hints : List JInt64),
    xs ≠ [] →
    Forall2 (fun x h => strSizehint c x = .ok h) xs hints →
    0 ≤ (hints.foldl JuliaLean.base.int.add (JuliaLean.base.int.lit .i64 0)).val →
    printToString c ds a xs =
      bufferRun ds a (fun io (_ : Unit) => do for x in xs do printArg c ds a io x))

/-- `string(xs...)` and `string_with_env(env, xs...)` concatenate the printed forms of their
arguments in order and propagate an argument's `print` exception; `string(::Symbol)` is the
symbol's name. -/
def StringBuilding : Prop :=
  ∀ {E V Ty : Type} (c : JuliaLean.base.intfuncs.DigitCallees) (ds : JInt64 × JInt64)
    (a : AnyOps V Ty) (xs : List (StrArg E V)) (env : SprintContext E V) (symbol : JuliaSymbol),
    (∀ x ∈ xs, PrintsBytes ds x) →
    (∀ out, printToString c ds a xs = .ok out →
      ∃ outs, xs.mapM (fun x => printToString c ds a [x]) = .ok outs ∧
        out.bytes = (outs.map (·.bytes)).flatten) ∧
    stringWithEnv c ds a env ([] : List (StrArg E V)) = .ok ⟨[]⟩ ∧
    stringSymbol symbol = ⟨symbol.name⟩ ∧
    (∀ (e : E), printToString c ds a [StrArg.other (fun _ => throwCallback e)] =
      .error (.callback e)) ∧
    stringWithEnv c ds a .none xs = printToString c ds a xs

/-! ## 4. Character and string output -/

/-- `print(io, s::AbstractString)` writes the UTF-8 bytes of each character of `s` in order and
`write(io, s::AbstractString)` returns their count; `print` of a `String` or `SubString{String}`
writes its bytes. -/
def StringWrites : Prop :=
  ∀ {S R CU CT E V : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (s : S) (cs : List JChar) (r : Rec),
    IterYields ops s cs →
    printAbstractString ops (recCharIO (E := E) (V := V) ds) (.plain ()) s r =
      .ok () { r with bytes := r.bytes ++ charBytes cs } ∧
    writeAbstractString ops (recCharIO (E := E) (V := V) ds) (.plain ()) s r =
      .ok (JInt.wrap .i64 (charBytes cs).length) { r with bytes := r.bytes ++ charBytes cs } ∧
    (∀ str : JString,
      printConcreteString (recUnsafeWrite (E := E)) pointerStringPure sizeofJString () str r =
        .ok () { r with bytes := r.bytes ++ str.bytes }) ∧
    (∀ sub : JuliaLean.base.strings.substring.SubString JString,
      0 ≤ sub.offset.val → 0 ≤ sub.ncodeunits.val →
      printConcreteString (recUnsafeWrite (E := E)) pointerSubStringPure sizeofJSubString () sub r =
        .ok () { r with bytes := r.bytes ++
          (sub.string.bytes.drop sub.offset.val.toNat).take sub.ncodeunits.val.toNat })

/-- `show(io, s::AbstractString)` writes `"`, the output of `escape_string(io, s, "\"\$")`, and
`"`; a quote or `$` is written as a backslash and the character. -/
def QuotedString : Prop :=
  (∀ {S R CU CT E V : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
      (ds : JInt64 × JInt64) (P : JuliaLean.base.strings.unicode.Utf8proc)
      (digits : JuliaLean.base.intfuncs.DigitCallees) (s : S) (r r' : Rec),
    escapeStringIO ops (recCharIO (E := E) (V := V) ds) P digits (.plain ()) s
        [ascii 0x22, ascii 0x24] [] false false { r with bytes := [] } = .ok () r' →
      printQuoted ops (recCharIO (E := E) (V := V) ds) P digits (.plain ()) s r =
        .ok () { r' with bytes := r.bytes ++ [0x22] ++ r'.bytes ++ [0x22] }) ∧
  (∀ {S R CU CT E V : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
      (ds : JInt64 × JInt64) (P : JuliaLean.base.strings.unicode.Utf8proc) (s : S) (q : Nat)
      (r : Rec),
    (q = 0x22 ∨ q = 0x24) → IterYields ops s [ascii q] →
    printQuoted ops (recCharIO (E := E) (V := V) ds) P
        JuliaLean.Proofs.base.intfuncs.exactDigitCallees (.plain ()) s r =
      .ok () { r with bytes := r.bytes ++ [0x22, 0x5c, q.toUInt8, 0x22] })

/-! ## 5. Limited `text/plain` show -/

/-- The columns of a `String`'s characters (installed `textwidth`). -/
def displayCols (P : JuliaLean.base.strings.unicode.Utf8proc) (bytes : List UInt8) : Int :=
  if h : bytes.length < 2 ^ 62 then
    (stringChars ⟨bytes, h⟩).foldl (fun w c => w + JuliaLean.base.strings.unicode.textwidthChar P c) 0
  else 0

/-- `printstyled` that prints its arguments without styling. -/
def plainStyled {E V : Type} : PrintStyled (RecM E) Unit V :=
  fun io xs _ _ => do for x in xs do x io

/-- `show(io, MIME"text/plain", str; limit)` with an `Int` limit: a string whose text width fits
`limit - 2` columns is shown as `show(io, str)`; otherwise it is either shown in full or written
as the shown head, the elision marker and the shown tail, and the elided output fits the limit. -/
def LimitedShow : Prop :=
  ∀ {S R CU CT E V Ty : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc)
    (liftJ : JlError → E) (stringify : S → Except E S) (stringifyRepl : JString → Except E S)
    (concat : List (JuliaLean.base.strings.util.TruncPiece S (List JChar)) → Except E S)
    (s : S) (limit : JInt64) (r r' : Rec),
    let cio := recCharIO (E := E) (V := V) ds
    let digits := JuliaLean.Proofs.base.intfuncs.exactDigitCallees
    let clipped := if limit.val - 2 < 0 then 0 else limit.val - 2
    let tops := truncOps ops P liftJ stringify stringifyRepl concat
    let shown := printQuoted ops cio P digits (.plain ()) s
    2 ≤ limit.val →
    showTextPlain ops cio a plainStyled P digits liftJ stringify stringifyRepl concat (.plain ()) s
      (some limit) r = .ok () r' →
    (JuliaLean.base.strings.util.checkTextwidth tops s clipped = some (.ok true) →
      shown r = .ok () r') ∧
    (shown r ≠ .ok () r' →
      ∃ (head tail last : JuliaLean.base.strings.basic.Index) (h t : Rec),
        ops.lastindex s = .ok last ∧
        printQuotedView ops cio P digits (.plain ()) s (JuliaLean.base.int.lit .i64 1) head
          { r with bytes := [] } = .ok () h ∧
        printQuotedView ops cio P digits (.plain ()) s tail last { h with bytes := [] } = .ok () t ∧
        let units := if ops.codeunitSize (ops.codeunitType s) == JuliaLean.base.int.lit .i64 1 then
          "bytes" else "code units"
        let skipText := fun (skip : Int) => " ⋯ " ++ toString skip ++ " " ++ units ++ " ⋯ "
        ∃ (maxReplacement : JString) (afterhead : JuliaLean.base.strings.basic.Index),
          maxReplacement.bytes = (skipText (JuliaLean.base.int.mul (ops.ncodeunits s)
            (JuliaLean.base.int.lit .i64 100)).val).toUTF8.toList ∧
          JuliaLean.base.strings.util.stringTruncateBoundaries tops
            JuliaLean.base.strings.util.truncModeOps s clipped maxReplacement
            ⟨JuliaLean.base.strings.util.TruncMode.center⟩ = some (.ok (some (head, tail))) ∧
          JuliaLean.base.strings.basic.nextindOne ops s head = .ok afterhead ∧
          let marker := (skipText (tail.val - afterhead.val)).toUTF8.toList
          r'.bytes = r.bytes ++ h.bytes ++ marker ++ t.bytes ∧
          displayCols P (h.bytes ++ marker ++ t.bytes) ≤ limit.val)

/-! ## 6. `join` -/

/-- `join(io, iterator, delim[, last])` and `join(iterator[, delim[, last]])` print the items in
iteration order with `delim` between consecutive items and `last` (when given) between the final
two, for an iterator of non-annotated items (named gap `join-annotated`). -/
def JoinSpec : Prop :=
  (∀ {E V I X D St : Type} (ds : JInt64 × JInt64) (it : IterOps I X St) (itr : I)
      (items : List X) (showX : X → List UInt8) (showD : D → List UInt8) (delim last : D),
    IterOpsYields it itr items →
    let printX := fun (io : JIO Unit V) (x : X) =>
      liftShow (E := E) (bufferBytes ds (showX x) io)
    let printD := fun (io : JIO Unit V) (d : D) =>
      liftShow (E := E) (bufferBytes ds (showD d) io)
    (∃ out, joinString ds it printX printD itr (none, none) = some (.ok out) ∧
      out.bytes = joinBytes [] (items.map showX)) ∧
    (∃ out, joinString ds it printX printD itr (some delim, none) = some (.ok out) ∧
      out.bytes = joinBytes (showD delim) (items.map showX)) ∧
    (∃ out, joinString ds it printX printD itr (some delim, some last) = some (.ok out) ∧
      out.bytes = joinBytesLast (showD delim) (showD last) (items.map showX))) ∧
  (∀ {E V I X D St : Type} (ds : JInt64 × JInt64) (it : IterOps I X St) (itr : I)
      (items : List X) (showX : X → List UInt8) (showD : D → List UInt8) (delim last : D)
      (initial : JuliaLean.base.iobuffer.BufferState),
    IterOpsYields it itr items →
    newBufferState (JuliaLean.base.iobuffer.bitsConversions .i64)
      (some (JuliaLean.base.iobuffer.i 0)) = .ok initial →
    let p := liftPrims (E := E) (bufferPrims (V := V) ds)
    let printX := fun (io : JIO Unit V) (x : X) => printBytes p io (showX x)
    let printD := fun (io : JIO Unit V) (d : D) => printBytes p io (showD d)
    (∃ final rest, join3 it printX printD (.plain ()) itr delim initial = some (.ok ((), final)) ∧
      JuliaLean.base.iobuffer.takestring final =
        .ok (joinBytes (showD delim) (items.map showX)) rest) ∧
    (∃ final rest, join4 p it printX printD (.plain ()) itr delim last initial =
        some (.ok ((), final)) ∧
      JuliaLean.base.iobuffer.takestring final =
        .ok (joinBytesLast (showD delim) (showD last) (items.map showX)) rest))

/-! ## 7. `escape_string`, `unescape_string` -/

/-- `escape_string(s)` of a `String` (installed `String` methods, `esc = ('"',)`). -/
def escapeDefault {V Ty : Type} (rt : JuliaLean.base.strings.search.StringRuntime)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc)
    (s : JString) :=
  escapeString (JuliaLean.base.strings.search.stringBasic rt) ds a P
    JuliaLean.Proofs.base.intfuncs.exactDigitCallees s [ascii 0x22] [] false false

/-- `unescape_string(s)` of a `String`. -/
def unescapeDefault {V Ty : Type} (rt : JuliaLean.base.strings.search.StringRuntime)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (s : JString) :=
  unescapeString (JuliaLean.base.strings.search.stringBasic rt) ds a s []

/-- `unescape_string(escape_string(s)) == s`. -/
def RoundTrips {V Ty : Type} (rt : JuliaLean.base.strings.search.StringRuntime)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc)
    (s : JString) : Prop :=
  ∃ (out : JuliaString) (t : JString), escapeDefault rt ds a P s = .ok out ∧ t.bytes = out.bytes ∧
    ∃ back, unescapeDefault rt ds a t = .ok back ∧ back.bytes = s.bytes

/-- Default escape and unescape round-trip every `String` whose characters are malformed,
overlong, or have a code point at most `U+10FFFF`. -/
def EscapeRoundTripInRange : Prop :=
  ∀ {V Ty : Type} (rt : JuliaLean.base.strings.search.StringRuntime) (ds : JInt64 × JInt64)
    (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc) (s : JString),
    (∀ c ∈ stringChars s, ¬ wellFormed c ∨ ∃ u, codepointOf c = some u ∧ u ≤ 0x10ffff) →
    RoundTrips rt ds a P s

/-- Default escaping and unescaping round-trip valid strings within Unicode's code-point range. -/
def EscapeRoundTripValid : Prop :=
  ∀ {V Ty : Type} (rt : JuliaLean.base.strings.search.StringRuntime) (ds : JInt64 × JInt64)
    (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc) (s : JString),
    (∀ c ∈ stringChars s, wellFormed c ∧ ∃ u, codepointOf c = some u ∧ u ≤ 0x10ffff) →
    RoundTrips rt ds a P s

/-- Default escaping and unescaping round-trip every `String`, including invalid UTF-8. -/
def EscapeRoundTripAll : Prop :=
  ∀ {V Ty : Type} (rt : JuliaLean.base.strings.search.StringRuntime) (ds : JInt64 × JInt64)
    (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc) (s : JString),
    RoundTrips rt ds a P s

/-- `escape_string(s, esc; keep, ascii, fullhex)` of a string type with its own `iterate`. -/
def escapeOf {S R CU CT E V Ty : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E) (ds : JInt64 × JInt64)
    (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc) (s : S)
    (esc keep : List JChar) (asciiOnly fullhex : Bool) :=
  escapeString ops ds a P JuliaLean.Proofs.base.intfuncs.exactDigitCallees s esc keep asciiOnly
    fullhex

/-- `escape_string` returned `bytes`. -/
def Escapes {S R CU CT E V Ty : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E) (ds : JInt64 × JInt64)
    (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc) (s : S)
    (esc keep : List JChar) (asciiOnly fullhex : Bool) (bytes : List UInt8) : Prop :=
  ∃ out, escapeOf ops ds a P s esc keep asciiOnly fullhex = .ok out ∧ out.bytes = bytes

/-- With ASCII `esc` and `keep`, ASCII mode produces only ASCII bytes. -/
def EscapeAsciiOutput : Prop :=
  ∀ {S R CU CT E V Ty : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
      (ds : JInt64 × JInt64) (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc)
      (s : S) (esc keep : List JChar) (fullhex : Bool) (out : JuliaString),
    (∀ c ∈ esc ++ keep, JuliaLean.base.strings.basic.isasciiChar c = true) →
    escapeOf ops ds a P s esc keep true fullhex = .ok out → ∀ b ∈ out.bytes, b.toNat < 0x80

/-- `escape_string` options: with ASCII `esc`/`keep`, `ascii = true` writes only ASCII; a kept
character stays literal; an `esc` character gets a backslash; a non-ASCII character that is not
printable (or with `ascii = true`) is `\u` with 4 hex digits up to `U+FFFF` and `\U` with 8 above
under `fullhex`, and 2 or 4 digits otherwise unless the next character is a hex digit; printable
non-ASCII characters stay literal; `need_full_hex` and `escape_nul` as in the source. -/
def EscapeOptions : Prop :=
  EscapeAsciiOutput ∧
  (∀ {S R CU CT E V Ty : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
      (ds : JInt64 × JInt64) (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc)
      (s : S) (c : JChar) (asciiOnly fullhex : Bool) (h : JuliaLean.base.strings.basic.Index),
    IterYields ops s [c] → ops.lastindex s = .ok h → 0 ≤ h.val →
    Escapes ops ds a P s [] [c] asciiOnly fullhex (charUtf8Bytes c) ∧
    Escapes ops ds a P s [c] [] asciiOnly fullhex (0x5c :: charUtf8Bytes c)) ∧
  (∀ {S R CU CT E V Ty : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
      (ds : JInt64 × JInt64) (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc)
      (s : S) (c : JChar) (u : Nat) (asciiOnly : Bool) (h : JuliaLean.base.strings.basic.Index),
    IterYields ops s [c] → ops.lastindex s = .ok h → 0 ≤ h.val →
    JuliaLean.base.strings.basic.isasciiChar c = false → wellFormed c → codepointOf c = some u →
    (asciiOnly = true ∨ ¬ isPrint P c) →
    (u ≤ 0xffff → Escapes ops ds a P s [] [] asciiOnly true ([0x5c, 0x75] ++ hexPad u 4)) ∧
    (0xffff < u → Escapes ops ds a P s [] [] asciiOnly true ([0x5c, 0x55] ++ hexPad u 8))) ∧
  (∀ {S R CU CT E V Ty : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
      (ds : JInt64 × JInt64) (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc)
      (s : S) (c next : JChar) (u : Nat) (h : JuliaLean.base.strings.basic.Index) (out : JuliaString),
    IterYields ops s [c, next] → ops.lastindex s = .ok h → 0 ≤ h.val →
    JuliaLean.base.strings.basic.isasciiChar c = false → wellFormed c → codepointOf c = some u →
    0x80 ≤ u →
    escapeOf ops ds a P s [] [] true false = .ok out →
    let full := needFullHex (some next)
    (u ≤ 0xffff → ∃ rest, out.bytes = [0x5c, 0x75] ++ hexPad u (if full then 4 else 2) ++ rest) ∧
    (0xffff < u → ∃ rest, out.bytes = [0x5c, 0x55] ++ hexPad u (if full then 8 else 4) ++ rest)) ∧
  (∀ {S R CU CT E V Ty : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
      (ds : JInt64 × JInt64) (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc)
      (s : S) (c : JChar) (h : JuliaLean.base.strings.basic.Index),
    IterYields ops s [c] → ops.lastindex s = .ok h → 0 ≤ h.val →
    JuliaLean.base.strings.basic.isasciiChar c = false → wellFormed c → isPrint P c →
    Escapes ops ds a P s [] [] false false (charUtf8Bytes c)) ∧
  (∀ c : Option JChar,
    needFullHex c = c.elim false
      (JuliaLean.base.strings.unicode.isxdigit JuliaLean.base.strings.unicode.charOps) ∧
    escapeNul c = if c.elim false (fun x => ascii 0x30 ≤ x ∧ x ≤ ascii 0x37) then "\\x00" else "\\0")

/-- `unescape_string` returned `bytes`. -/
def Unescapes {S R CU CT E V Ty : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E) (ds : JInt64 × JInt64)
    (a : AnyOps V Ty) (s : S) (keep : List JChar) (bytes : List UInt8) : Prop :=
  ∃ out, unescapeString ops ds a s keep = .ok out ∧ out.bytes = bytes

def hexDigitChar (d : Nat) : JChar := ascii (if d < 10 then 0x30 + d else 0x57 + d)

/-- `unescape_string` keeps a backslash pair whose character is in `keep`, and decodes the
standard C escapes, `\x` hex bytes, `\u`/`\U` characters, and octal bytes. -/
def UnescapeOptions : Prop :=
  ∀ {S R CU CT E V Ty : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (s : S) (h : JuliaLean.base.strings.basic.Index),
    ops.lastindex s = .ok h → 0 ≤ h.val →
    (∀ c : JChar, IterYields ops s [ascii 0x5c, c] →
      Unescapes ops ds a s [c] (0x5c :: charUtf8Bytes c)) ∧
    (∀ code value : Nat,
      (code, value) ∈ [(0x61, 7), (0x62, 8), (0x74, 9), (0x6e, 10), (0x76, 11), (0x66, 12),
        (0x72, 13), (0x65, 27), (0x5c, 0x5c), (0x22, 0x22)] →
      IterYields ops s [ascii 0x5c, ascii code] → Unescapes ops ds a s [] [value.toUInt8]) ∧
    (∀ d : Nat, d < 16 → IterYields ops s [ascii 0x5c, ascii 0x78, hexDigitChar d] →
      Unescapes ops ds a s [] [d.toUInt8]) ∧
    (∀ d : Nat, d < 8 → IterYields ops s [ascii 0x5c, ascii (0x30 + d)] →
      Unescapes ops ds a s [] [d.toUInt8]) ∧
    (∀ d : Nat, d < 16 → IterYields ops s [ascii 0x5c, ascii 0x75, hexDigitChar d] →
      Unescapes ops ds a s [] (charUtf8Bytes (ascii d))) ∧
    (∀ d : Nat, d < 16 → IterYields ops s [ascii 0x5c, ascii 0x55, hexDigitChar d] →
      Unescapes ops ds a s [] (charUtf8Bytes (ascii d)))

/-- `b"..."` is `codeunits(unescape_string(s))` of the `String` literal. -/
def ByteStringMacro : Prop :=
  ∀ {V Ty : Type} (rt : JuliaLean.base.strings.search.StringRuntime) (ds : JInt64 × JInt64)
    (a : AnyOps V Ty) (s : JString),
    (∀ out, unescapeString (JuliaLean.base.strings.search.stringBasic rt) ds a s [] = .ok out →
      bStr rt ds a s = .ok ⟨⟨out.bytes⟩⟩) ∧
    (∀ e, unescapeString (JuliaLean.base.strings.search.stringBasic rt) ds a s [] = .error e →
      bStr rt ds a s = .error e)

/-! ## 8. Raw strings -/

/-- The characters `escape_raw_string` writes: backslashes before a delimiter and at the end of
the string are doubled, and the delimiter gets one backslash. -/
def rawEscapeChars (delim : JChar) : Nat → List JChar → List JChar
  | escapes, [] => List.replicate escapes (ascii 0x5c)
  | escapes, c :: rest =>
    if c = ascii 0x5c then ascii 0x5c :: rawEscapeChars delim (escapes + 1) rest
    else List.replicate (if c = delim then escapes + 1 else 0) (ascii 0x5c) ++
      c :: rawEscapeChars delim 0 rest

/-- `escape_raw_string(io, s, delim)` writes the doubled form and returns the number of inserted
backslashes; `escape_raw_string(s, delim)` returns `s` itself when none are inserted; `raw"..."`
returns its input. -/
def RawStringSpec : Prop :=
  ∀ {S R CU CT E V Ty : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (s : S) (cs : List JChar) (delim : JChar) (r : Rec),
    IterYields ops s cs →
    let expected := rawEscapeChars delim 0 cs
    let added := expected.length - cs.length
    escapeRawStringIO ops (recCharIO (E := E) (V := V) ds) (.plain ()) s delim r =
      .ok (JInt.wrap .i64 added) { r with bytes := r.bytes ++ charBytes expected } ∧
    (added = 0 → escapeRawString ops ds a s delim = .ok (RawStringResult.original s)) ∧
    (0 < added → 0 ≤ (JuliaLean.base.strings.basic.sizeofString ops s).val →
      escapeRawString ops ds a s delim = .ok (RawStringResult.copied (charBytes expected))) ∧
    rawStr s = s

/-! ## 9. Multiline strings -/

/-- `indentation(str; tabwidth)`: spaces count one column, a tab moves to the next multiple of
`tabwidth`; the count stops at the first other character. -/
def indentationSpecValue (tabwidth : Int) : Int → List JChar → Int × Bool
  | count, [] => (count, true)
  | count, c :: rest =>
    if c = ascii 0x20 then indentationSpecValue tabwidth (count + 1) rest
    else if c = ascii 0x09 then
      indentationSpecValue tabwidth ((count + tabwidth).tdiv tabwidth * tabwidth) rest
    else (count, false)

def spaces (n : Int) : List UInt8 := List.replicate n.toNat 0x20

/-- The text of `unindent(str, indent; tabwidth)`: leading whitespace of each line is replaced by
spaces up to the column, less `indent`. -/
def unindentSpecLoop (indent tabwidth : Int) : Bool → Int → List JChar → List UInt8
  | cutting, column, [] => if cutting then spaces (column - indent) else []
  | true, column, c :: rest =>
    if c = ascii 0x20 then unindentSpecLoop indent tabwidth true (column + 1) rest
    else if c = ascii 0x09 then
      unindentSpecLoop indent tabwidth true ((column + tabwidth).tdiv tabwidth * tabwidth) rest
    else if c = ascii 0x0a then
      spaces (column - indent) ++ charUtf8Bytes c ++ unindentSpecLoop indent tabwidth true 0 rest
    else
      spaces (column - indent) ++ charUtf8Bytes c ++
        unindentSpecLoop indent tabwidth false (column + 1) rest
  | false, column, c :: rest =>
    if c = ascii 0x09 then
      let updated := (column + tabwidth).tdiv tabwidth * tabwidth
      spaces (updated - column) ++ unindentSpecLoop indent tabwidth false updated rest
    else if c = ascii 0x0a then
      charUtf8Bytes c ++ unindentSpecLoop indent tabwidth true 0 rest
    else charUtf8Bytes c ++ unindentSpecLoop indent tabwidth false (column + 1) rest

/-- `indentation` and `unindent` with a positive `tabwidth` and no `Int` overflow compute the
columns above; `tabwidth == 0` throws `DivideError` at the first tab. -/
def IndentationSpec : Prop :=
  (∀ {S R CU CT E : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
      (s : S) (cs : List JChar) (tabwidth : JInt64),
    IterYields ops s cs → 0 < tabwidth.val → (cs.length + 1) * tabwidth.val < 2 ^ 62 →
    let v := indentationSpecValue tabwidth.val 0 cs
    indentation ops s tabwidth = .ok (JInt.wrap .i64 v.1, v.2)) ∧
  (∀ {S R CU CT E : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
      (ds : JInt64 × JInt64) (s : S) (cs : List JChar) (indent tabwidth : JInt64),
    IterYields ops s cs → 0 < tabwidth.val → (cs.length + 1) * tabwidth.val < 2 ^ 62 →
    0 < indent.val → indent.val < 2 ^ 62 →
    0 ≤ (JuliaLean.base.strings.basic.sizeofString ops s).val →
    unindent ops ds s indent tabwidth =
      .ok (.built (unindentSpecLoop indent.val tabwidth.val true 0 cs))) ∧
  (∀ {S R CU CT E : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
      (ds : JInt64 × JInt64) (s : S) (tabwidth : JInt64),
    unindent ops ds s (JuliaLean.base.int.lit .i64 0) tabwidth = .ok (.original s)) ∧
  (∀ {S R CU CT E : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
      (s : S) (pre rest : List JChar),
    IterYields ops s (pre ++ ascii 0x09 :: rest) → (∀ c ∈ pre, c = ascii 0x20) →
    indentation ops s (JuliaLean.base.int.lit .i64 0) = .error (.jl .divideError))

/-! ## 10. `String` and `AnnotatedString` from characters -/

/-- The regions of `AnnotatedString(chars)`: each annotation of the character at code-unit
position `point` covers `point:point`. -/
def expectedAnnotations : Nat → List AnnotatedChar → List RegionAnnotation
  | _, [] => []
  | point, c :: rest =>
    c.annotations.map (fun annotation => ⟨point, point, annotation⟩) ++
      expectedAnnotations (point + (charUtf8Bytes c.char).length) rest

/-- `String(v::AbstractVector{Char})` is the concatenation of the characters' code units;
`String(v::AbstractVector{<:AbstractChar})` prints each character converted to `Char`;
`AnnotatedString(v)` keeps the characters in order with each annotation at its byte position. -/
def CharacterVectors : Prop :=
  (∀ cs : List JChar, ∃ out, stringOfChars cs = .ok out ∧ out.bytes = charBytes cs) ∧
  (∀ {C E V Ty : Type} (cops : JuliaLean.base.strings.unicode.CharOps C) (ds : JInt64 × JInt64)
      (a : AnyOps V Ty) (chars : List C) (cs : List JChar),
    Forall2 (fun c ch => cops.toChar c = .ok ch) chars cs →
    ∃ out, stringOfAbstractChars (E := E) cops ds a chars = .ok out ∧ out.bytes = charBytes cs) ∧
  (∀ chars : List AnnotatedChar, ∃ out, annotatedStringOfChars chars = .ok out ∧
    out.bytes = charBytes (chars.map (·.char)) ∧ out.annotations = expectedAnnotations 1 chars)

open JuliaLean.Reasonable

def CharacterVectorsReasonable : Prop :=
  (∀ cs : List JChar, ReasonableInt cs.length →
    ∃ out, stringOfChars cs = .ok out ∧ out.bytes = charBytes cs) ∧
  (∀ {C E V Ty : Type} (cops : JuliaLean.base.strings.unicode.CharOps C) (ds : JInt64 × JInt64)
      (a : AnyOps V Ty) (chars : List C) (cs : List JChar),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 →
    ReasonableInt chars.length → ReasonableInt cs.length →
    Forall2 (fun c ch => cops.toChar c = .ok ch) chars cs →
    ∃ out, stringOfAbstractChars (E := E) cops ds a chars = .ok out ∧ out.bytes = charBytes cs) ∧
  (∀ chars : List AnnotatedChar, ReasonableInt chars.length →
    (∀ c ∈ chars, ReasonableInt c.annotations.length ∧
      ∀ annotation ∈ c.annotations, ReasonableInt annotation.utf8ByteSize) →
    ∃ out, annotatedStringOfChars chars = .ok out ∧
    out.bytes = charBytes (chars.map (·.char)) ∧ out.annotations = expectedAnnotations 1 chars)

theorem CharacterVectorsReasonable_weaken (h : CharacterVectors) : CharacterVectorsReasonable :=
  ⟨fun cs _ => h.1 cs, fun cops ds a chars cs _ _ _ _ => h.2.1 cops ds a chars cs,
    fun chars _ _ => h.2.2 chars⟩

section CharacterCounts

open JuliaLean.Proofs.base.int
open JuliaLean.Proofs.base.char (storedCount charUtf8Bytes_length ncodeunits_count)

private theorem widthOfSuccessfulDiv {E : Type} {F : Type 1} {α β : Type} (mapErr : E → F)
    (quotient : Except E α) (f : α → β) (width : β)
    (h : (quotient.mapError mapErr).bind (fun q => .ok (f q)) = .ok width) :
    quotient.bind (fun q => .ok (f q)) = .ok width := by
  cases quotient with
  | error e => simp only [Except.mapError, Except.bind] at h; cases h
  | ok q =>
    have he := Except.ok.inj (show Except.ok (f q) = Except.ok width from h)
    exact congrArg Except.ok he

private theorem charLiftDiv {α : Type} (quotient : Jl α) :
    JuliaLean.base.char.liftJl quotient =
      quotient.mapError JuliaLean.base.char.CharError.foreign := by
  cases quotient <;> rfl

private theorem nativeCharWidth (c : JChar) :
    JuliaLean.base.char.ncodeunits_Char (int.lit .i64 4)
      (fun x y => JInt.div x y) JuliaLean.base.char.charBitOps (· == 0) c =
    .ok (JInt.wrap .i64 (charUtf8Bytes c).length) := by
  rw [charUtf8Bytes_length]
  have h := ncodeunits_count c
  have hsize : (↑(int.sizeofT .u32) : Int) = 4 := rfl
  rw [hsize] at h
  simp only [JuliaLean.base.char.ncodeunits_Char, JuliaLean.base.char.divInt64,
    JuliaLean.base.char.iszeroUInt32, charLiftDiv, Bind.bind, Pure.pure, Except.pure] at h
  simp only [JuliaLean.base.char.ncodeunits_Char, Bind.bind, Pure.pure, Except.pure]
  apply widthOfSuccessfulDiv JuliaLean.base.char.CharError.foreign
  exact h

private def countCodeunits (v : JChar) (count : JInt .i64) :
    Jl (ForInStep (JInt .i64)) := do
  let n ← JuliaLean.base.char.ncodeunits_Char (int.lit .i64 4)
    (fun x y => JInt.div x y) JuliaLean.base.char.charBitOps (· == 0) v
  pure (.yield (int.add count n))

private theorem addCount (a b : Int) :
    int.add (JInt.wrap .i64 a) (JInt.wrap .i64 b) = JInt.wrap .i64 (a + b) := by
  apply Subtype.ext
  simp only [int.add, add_int_val, JInt.wrap, wrapInt_add_left, wrapInt_add_right]

private theorem charCountStep (c : JChar) (z : Int) :
    countCodeunits c (JInt.wrap .i64 z) =
      .ok (.yield (JInt.wrap .i64 (z + (charUtf8Bytes c).length))) := by
  unfold countCodeunits
  rw [nativeCharWidth]
  change Except.ok (ForInStep.yield (int.add (JInt.wrap .i64 z)
    (JInt.wrap .i64 (charUtf8Bytes c).length))) = _
  rw [addCount]

private def countResult (cs : List JChar) (z : Int) : Jl (JInt .i64) :=
  .ok (JInt.wrap .i64 (z + (charBytes cs).length))

private theorem countResultCons (c : JChar) (cs : List JChar) (z : Int) :
    countResult (c :: cs) z = countResult cs (z + (charUtf8Bytes c).length) := by
  simp only [countResult, charBytes, List.map_cons, List.flatten_cons, List.length_append,
    Int.natCast_add, Int.add_assoc]

private theorem forInYield {α β E : Type} (f : α → β → Except E (ForInStep β))
    (c : α) (cs : List α) (x y : β) (h : f c x = .ok (.yield y)) :
    (forIn (c :: cs) x f : Except E β) = forIn cs y f := by
  rw [List.forIn_cons, h]
  rfl

private theorem countLoopCons (c : JChar) (cs : List JChar) (z : Int) :
    (forIn (c :: cs) (JInt.wrap .i64 z) countCodeunits : Jl (JInt .i64)) =
      forIn cs (JInt.wrap .i64 (z + (charUtf8Bytes c).length)) countCodeunits :=
  forInYield countCodeunits c cs _ _ (charCountStep c z)

private theorem charsCount (cs : List JChar) (z : Int) :
    (forIn cs (JInt.wrap .i64 z) countCodeunits : Jl (JInt .i64)) = countResult cs z := by
  induction cs generalizing z with
  | nil =>
    simp only [countResult, charBytes, List.map_nil, List.flatten_nil, List.length_nil,
      List.forIn_nil, Int.ofNat_zero, Int.add_zero, Pure.pure, Except.pure]
  | cons c cs ih =>
    exact (countLoopCons c cs z).trans ((ih (z + (charUtf8Bytes c).length)).trans
      (countResultCons c cs z).symm)

private theorem charOutputLength (cs : List JChar) : (charBytes cs).length ≤ 4 * cs.length := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    have hc : (charUtf8Bytes c).length ≤ 4 := by
      rw [charUtf8Bytes_length]
      unfold storedCount
      split <;> (try split) <;> (try split) <;> omega
    simp only [charBytes, List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    change (charBytes cs).length ≤ 4 * cs.length at ih
    change (charUtf8Bytes c).length + (charBytes cs).length ≤ 4 * (cs.length + 1)
    omega

private theorem stringOfCharsReasonable (cs : List JChar) (hc : ReasonableInt cs.length) :
    stringOfChars cs = .ok ⟨charBytes cs⟩ := by
  have hb := charOutputLength cs
  change cs.length ≤ 2 ^ 31 at hc
  have hval : (JInt.wrap .i64 (charBytes cs).length).val = (charBytes cs).length :=
    wrapInt_of_inRange .i64 _ (by
      change -9223372036854775808 ≤ (↑(charBytes cs).length : Int) ∧
        (↑(charBytes cs).length : Int) ≤ 9223372036854775807
      omega)
  have hn : ¬ (JInt.wrap .i64 (charBytes cs).length).val < 0 := by rw [hval]; omega
  change ((do
    let count ← forIn cs (JInt.wrap .i64 0) countCodeunits
    if count.val < 0 then do
      let _ ← (.error (.argumentError "String length must be non-negative") : Jl Unit)
      pure ⟨charBytes cs⟩
    else pure ⟨charBytes cs⟩) : Jl JuliaString) = _
  simp only [charsCount, countResult, Int.zero_add, Bind.bind, Except.bind, hn, if_false,
    Pure.pure, Except.pure]

private theorem repeatedCharacterBytes (c : JChar) (n : Nat) :
    (charBytes (List.replicate n c)).length = n * (charUtf8Bytes c).length := by
  induction n with
  | zero => simp [charBytes, Nat.zero_mul]
  | succ n ih =>
    simp only [List.replicate_succ, charBytes, List.map_cons, List.flatten_cons, List.length_append]
    change (charUtf8Bytes c).length + (charBytes (List.replicate n c)).length = _
    rw [ih, Nat.succ_mul, Nat.add_comm]

private theorem stringOfCharsNegativeCount (cs : List JChar)
    (negative : (JInt.wrap .i64 (charBytes cs).length).val < 0) :
    stringOfChars cs = .error (.argumentError "String length must be non-negative") := by
  change ((do
    let count ← forIn cs (JInt.wrap .i64 0) countCodeunits
    if count.val < 0 then do
      let _ ← (.error (.argumentError "String length must be non-negative") : Jl Unit)
      pure ⟨charBytes cs⟩
    else pure ⟨charBytes cs⟩) : Jl JuliaString) = _
  simp only [charsCount, countResult, Int.zero_add, Bind.bind, Except.bind, negative, if_true]

/-- The full contract admits character lists whose native allocation size wraps. -/
theorem characterVectorsUnrestrictedCount : ¬ CharacterVectors := by
  intro claimed
  let c : JChar := 0xf0908080
  let cs := List.replicate 2305843009213693952 c
  have width : (charUtf8Bytes c).length = 4 := by
    rw [charUtf8Bytes_length]
    decide
  have count : (charBytes cs).length = 9223372036854775808 := by
    rw [show cs = List.replicate 2305843009213693952 c from rfl, repeatedCharacterBytes, width]
  obtain ⟨out, built, _⟩ := claimed.1 cs
  have negative : (JInt.wrap .i64 (charBytes cs).length).val < 0 := by
    rw [count]
    decide
  rw [stringOfCharsNegativeCount cs negative] at built
  cases built

private def addAnnotation (point : Nat) (tag : String) (acc : List RegionAnnotation) :
    Jl (ForInStep (List RegionAnnotation)) :=
  .ok (.yield (acc ++ [⟨point, point, tag⟩]))

private theorem collectAnnotations (point : Nat) (tags : List String)
    (acc : List RegionAnnotation) :
    (forIn tags acc (addAnnotation point) : Jl (List RegionAnnotation)) =
      .ok (acc ++ tags.map (fun tag => ⟨point, point, tag⟩)) := by
  induction tags generalizing acc with
  | nil => simp only [List.forIn_nil, List.map_nil, List.append_nil, Pure.pure, Except.pure]
  | cons tag tags ih =>
    have step := forInYield (addAnnotation point) tag tags acc
      (acc ++ [⟨point, point, tag⟩]) rfl
    rw [step, ih]
    simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append]

private def annotateNext (c : AnnotatedChar) (state : List RegionAnnotation × Nat) :
    Jl (ForInStep (List RegionAnnotation × Nat)) := do
  let annotations ← forIn c.annotations state.1 (addAnnotation state.2)
  pure (.yield (annotations, state.2 + (charUtf8Bytes c.char).length))

private theorem annotateNextOk (c : AnnotatedChar) (acc : List RegionAnnotation) (point : Nat) :
    annotateNext c (acc, point) =
      .ok (.yield (acc ++ c.annotations.map (fun tag => ⟨point, point, tag⟩),
        point + (charUtf8Bytes c.char).length)) := by
  simp only [annotateNext, collectAnnotations, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem collectCharacterAnnotations (chars : List AnnotatedChar)
    (acc : List RegionAnnotation) (point : Nat) :
    ∃ stop, (forIn chars (acc, point) annotateNext : Jl (List RegionAnnotation × Nat)) =
      .ok (acc ++ expectedAnnotations point chars, stop) := by
  induction chars generalizing acc point with
  | nil =>
    exact ⟨point, by simp only [expectedAnnotations, List.forIn_nil, List.append_nil,
      Pure.pure, Except.pure]⟩
  | cons c chars ih =>
    rw [forInYield annotateNext c chars _ _ (annotateNextOk c acc point)]
    obtain ⟨stop, finish⟩ := ih (acc ++ c.annotations.map (fun tag => ⟨point, point, tag⟩))
      (point + (charUtf8Bytes c.char).length)
    exact ⟨stop, by simpa only [expectedAnnotations, List.append_assoc] using finish⟩

private theorem annotatedStringReasonable (chars : List AnnotatedChar)
    (hlen : ReasonableInt chars.length) :
    annotatedStringOfChars chars =
      .ok ⟨charBytes (chars.map (·.char)), expectedAnnotations 1 chars⟩ := by
  have hchars : ReasonableInt (chars.map (·.char)).length := by simpa only [List.length_map]
  obtain ⟨stop, hannot⟩ := collectCharacterAnnotations chars [] 1
  change ((do
    let text ← stringOfChars (chars.map (·.char))
    let annots ← forIn chars ([], 1) annotateNext
    pure ⟨text.bytes, annots.1⟩) : Jl AnnotatedText) = _
  simp only [stringOfCharsReasonable _ hchars, hannot, List.nil_append, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

private def appendState (data : List UInt8) (used : Nat) : iobuffer.BufferState :=
  { iobuffer.newBuf data true true true true false iobuffer.imaxval with
    size := iobuffer.i used, ptr := iobuffer.i ((used : Int) + 1) }

private theorem appendLit {n : Int} (h : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807) :
    (iobuffer.i n).val = n := wrapInt_of_inRange .i64 _ h

private theorem appendAdd (a b : Int) : iobuffer.i a + iobuffer.i b = iobuffer.i (a + b) := by
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 a + wrapInt .i64 b) = wrapInt .i64 (a + b)
  rw [wrapInt_add_left, wrapInt_add_right]

private theorem appendSub (a b : Int) : iobuffer.i a - iobuffer.i b = iobuffer.i (a - b) := by
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 a - wrapInt .i64 b) = wrapInt .i64 (a - b)
  rw [wrapInt_sub_left, wrapInt_sub_right]

private theorem appendZeroVal : (iobuffer.i 0).val = 0 := rfl

private theorem appendOneVal : (iobuffer.i 1).val = 1 := rfl

private theorem appendUsedSpan (data : List UInt8) (n : Nat) :
    iobuffer.getUsedSpan (appendState data n) = .ok (iobuffer.i 1, iobuffer.i n) := rfl

local macro "buffer_state_simp" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
    get, getThe, MonadStateOf.get, EStateM.get, set, MonadStateOf.set, EStateM.set,
    Bool.not_true, Bool.not_false, Bool.true_eq, Bool.false_eq_true, if_false, if_true,
    ↓reduceIte, $hs,*])

private theorem appendTake (bytes padding : List UInt8) (h : bytes.length ≤ 2 ^ 60) :
    takeStringBufferState (appendState (bytes ++ padding) bytes.length) = .ok bytes := by
  have hsize : (iobuffer.i bytes.length).val = bytes.length := appendLit (by omega)
  have hlen : (iobuffer.rangeLength (iobuffer.i 1) (iobuffer.i bytes.length)).val = bytes.length := by
    unfold iobuffer.rangeLength
    rw [appendOneVal, hsize]
    by_cases hz : bytes.length = 0
    · simp only [hz, Int.ofNat_zero, show (0 : Int) < 1 by decide, if_true, appendZeroVal]
    · simp only [show ¬ (bytes.length : Int) < 1 by omega, if_false, appendSub, appendAdd,
        Int.sub_add_cancel, hsize]
  have hslice : iobuffer.slice (bytes ++ padding) (iobuffer.i 1).val (iobuffer.i bytes.length).val = bytes := by
    simp only [iobuffer.slice, appendOneVal, hsize, Int.sub_add_cancel, Int.sub_self,
      Int.toNat_zero, Int.toNat_natCast, List.drop_zero, List.take_left]
  have hspan : iobuffer.getUsedSpan (appendState (bytes ++ padding) bytes.length) =
      .ok (iobuffer.i 1, iobuffer.i bytes.length) := appendUsedSpan _ _
  have hmemory : (appendState (bytes ++ padding) bytes.length).isMemory = true := rfl
  have hwrite : (appendState (bytes ++ padding) bytes.length).writable = true := rfl
  have hreinit : (appendState (bytes ++ padding) bytes.length).reinit = false := rfl
  have hdata : (appendState (bytes ++ padding) bytes.length).data = bytes ++ padding := rfl
  unfold takeStringBufferState iobuffer.takestring EStateM.run
  buffer_state_simp [hmemory, hwrite, hreinit, hspan, hdata, iobuffer.lift, hlen, hslice]
  by_cases hz : bytes = []
  · simp only [hz, List.length_nil, Int.ofNat_zero, if_true]
  · have hne : (bytes.length : Int) ≠ 0 := by
      intro he
      apply hz
      apply List.length_eq_zero_iff.mp
      omega
    simp only [hne, if_false]

end CharacterCounts

/-! ## 11. `IOBuffer` views of strings -/

/-- `IOBuffer(s::String)` and `IOBuffer(s::SubString{String})` are read-only buffers over the
string's bytes, the latter over the `sizeof(s)` bytes after its stored offset. -/
def StringIOViews : Prop :=
  (∀ s : JuliaString, s.bytes.length < 2 ^ 62 →
    ∃ st, ioBufferString s = .ok st ∧ st.data = s.bytes ∧ st.readable = true ∧
      st.writable = false ∧ st.ptr.val = 1 ∧ st.size.val = s.bytes.length) ∧
  (∀ sub : JuliaSubString, sub.offset + sub.byteCount ≤ sub.string.bytes.length →
    sub.string.bytes.length < 2 ^ 62 →
    ∃ st, ioBufferSubString sub = .ok st ∧
      st.data = (sub.string.bytes.drop sub.offset).take sub.byteCount ∧ st.readable = true ∧
      st.writable = false ∧ st.ptr.val = 1 ∧ st.size.val = sub.byteCount)

/-! ## Registry entries -/

end JuliaLean.Proofs.base.strings.io

namespace JuliaLean.Derived.Topic4.Group19

open JuliaLean JuliaLean.base.show JuliaLean.base.strings.io

theorem ShowcovStringsBStringCodeunits_proven :
    JuliaLean.Proofs.base.strings.io.ByteStringMacro := by
  intro V Ty rt ds a s
  constructor
  · intro out h
    change Except.bind
      (unescapeString (JuliaLean.base.strings.search.stringBasic rt) ds a s [])
      (fun str => Except.ok (⟨⟨str.bytes⟩⟩ : JuliaLean.base.strings.io.QuoteNode)) = _
    rw [h]
    rfl
  · intro e h
    change Except.bind
      (unescapeString (JuliaLean.base.strings.search.stringBasic rt) ds a s [])
      (fun str => Except.ok (⟨⟨str.bytes⟩⟩ : JuliaLean.base.strings.io.QuoteNode)) = _
    rw [h]
    rfl

end JuliaLean.Derived.Topic4.Group19

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace JuliaLean.Derived.Topic8.Group8
open JuliaLean JuliaLean.base JuliaLean.base.show JuliaLean.base.strings.io
open JuliaLean.Proofs.base.strings.io

theorem g8IoCoreFinallyOk {ε σ : Type} (enter leave : σ → σ)
    (body : EStateM ε σ Unit) (initial after : σ)
    (h : body (enter initial) = .ok () after) :
    (do
      modify enter
      tryFinally body (modify leave) : EStateM ε σ Unit) initial =
      .ok () (leave after) := by
  simp only [tryFinally, Bind.bind, EStateM.bind,
    modify, MonadState.modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    MonadFinally.tryFinally', Functor.map, EStateM.map, h] <;> rfl

theorem g8IoCoreFinallyError {ε σ : Type} (enter leave : σ → σ)
    (body : EStateM ε σ Unit) (initial after : σ) (error : ε)
    (h : body (enter initial) = .error error after) :
    (do
      modify enter
      tryFinally body (modify leave) : EStateM ε σ Unit) initial =
      .error error (leave after) := by
  simp only [tryFinally, Bind.bind, EStateM.bind,
    modify, MonadState.modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    MonadFinally.tryFinally', Functor.map, EStateM.map, h] <;> rfl

def g8IoCoreForall2 {α β : Type} (R : α → β → Prop)
    (xs : List α) (ys : List β) : Prop :=
  xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, R p.1 p.2

theorem g8IoCoreForall2Cons {α β : Type} (R : α → β → Prop)
    (x : α) (xs : List α) (b : β) (bs : List β)
    (h : g8IoCoreForall2 R (x :: xs) (b :: bs)) :
    R x b ∧ g8IoCoreForall2 R xs bs := by
  constructor
  · exact h.2 (x, b) (by
      change (x, b) ∈ (x, b) :: xs.zip bs
      exact List.mem_cons_self)
  · refine ⟨?_, ?_⟩
    · have he : xs.length + 1 = bs.length + 1 := by
        simpa only [List.length_cons] using h.1
      exact Nat.succ.inj he
    intro p hp
    exact h.2 p (by
      change p ∈ (x, b) :: xs.zip bs
      exact List.mem_cons_of_mem (x, b) hp)

theorem g8IoCoreForLoopCons {ε σ : Type} (action : EStateM ε σ Unit)
    (rest : List (EStateM ε σ Unit)) (initial : σ) :
    (do for next in action :: rest do next : EStateM ε σ Unit) initial =
      (match action initial with
      | .ok _ state => (do for next in rest do next : EStateM ε σ Unit) state
      | .error error state => .error error state) := by
  simp only [List.forIn_cons, bind_assoc, pure_bind]
  simp only [Bind.bind, EStateM.bind]
  cases action initial <;> rfl

theorem g8IoCoreForLoopAppends {ε σ α : Type}
    (put : σ → List α → σ)
    (put_nil : ∀ state, put state [] = state)
    (put_append : ∀ state left right, put (put state left) right = put state (left ++ right))
    (actions : List (EStateM ε σ Unit)) (chunks : List (List α))
    (h : g8IoCoreForall2 (fun action bytes =>
      ∀ state, action state = .ok () (put state bytes)) actions chunks) (initial : σ) :
    (do for action in actions do action : EStateM ε σ Unit) initial =
      .ok () (put initial chunks.flatten) := by
  induction actions generalizing chunks initial with
  | nil =>
    have hc : chunks = [] := List.eq_nil_of_length_eq_zero h.1.symm
    subst chunks
    simp only [List.forIn_nil, List.flatten_nil, put_nil] <;> rfl
  | cons action rest ih =>
    cases chunks with
    | nil =>
      have hbad : Nat.succ rest.length = 0 := by
        simpa only [List.length_cons, List.length_nil, Nat.succ_eq_add_one] using h.1
      exact False.elim (Nat.noConfusion hbad)
    | cons bytes chunks =>
      obtain ⟨hx, ht⟩ := g8IoCoreForall2Cons _ action rest bytes chunks h
      rw [g8IoCoreForLoopCons, hx initial]
      simpa only [List.flatten_cons, put_append] using
        ih chunks ht (put initial bytes)

theorem g8IoCoreForLoopThrows {ε σ α : Type}
    (put : σ → List α → σ)
    (put_nil : ∀ state, put state [] = state)
    (put_append : ∀ state left right, put (put state left) right = put state (left ++ right))
    (before after : List (EStateM ε σ Unit)) (chunks : List (List α))
    (bad : EStateM ε σ Unit) (error : ε)
    (h : g8IoCoreForall2 (fun action bytes =>
      ∀ state, action state = .ok () (put state bytes)) before chunks)
    (hb : ∀ state, bad state = .error error state) (initial : σ) :
    (do for action in before ++ bad :: after do action : EStateM ε σ Unit) initial =
      .error error (put initial chunks.flatten) := by
  induction before generalizing chunks initial with
  | nil =>
    have hc : chunks = [] := List.eq_nil_of_length_eq_zero h.1.symm
    subst chunks
    simp only [List.nil_append, List.flatten_nil, put_nil]
    rw [g8IoCoreForLoopCons, hb initial]
  | cons action before ih =>
    cases chunks with
    | nil =>
      have hbad : Nat.succ before.length = 0 := by
        simpa only [List.length_cons, List.length_nil, Nat.succ_eq_add_one] using h.1
      exact False.elim (Nat.noConfusion hbad)
    | cons bytes chunks =>
      obtain ⟨hx, ht⟩ := g8IoCoreForall2Cons _ action before bytes chunks h
      simp only [List.cons_append]
      rw [g8IoCoreForLoopCons, hx initial]
      simpa only [List.flatten_cons, put_append] using
        ih chunks ht (put initial bytes)

theorem g8IoCoreForall2Append {α β : Type} (R : α → β → Prop)
    (xs xs' : List α) (ys ys' : List β)
    (h : g8IoCoreForall2 R xs ys) (h' : g8IoCoreForall2 R xs' ys') :
    g8IoCoreForall2 R (xs ++ xs') (ys ++ ys') := by
  refine ⟨by simp only [List.length_append, h.1, h'.1], ?_⟩
  rw [List.zip_append h.1]
  intro p hp
  cases List.mem_append.mp hp with
  | inl hp => exact h.2 p hp
  | inr hp => exact h'.2 p hp

theorem recLockedOk {E V : Type} (ds : JInt64 × JInt64)
    (body : RecM E Unit) (r r' : Rec)
    (h : body { r with depth := r.depth + 1 } = .ok () r') :
    lockedAll (recPrims (V := V) ds) (.plain ()) body r =
      .ok () { r' with depth := r'.depth - 1 } := by
  simpa only [lockedAll, lockIO, unlockIO, recPrims] using
    g8IoCoreFinallyOk
      (fun state : Rec => { state with depth := state.depth + 1 })
      (fun state : Rec => { state with depth := state.depth - 1 })
      body r r' h

theorem recLockedError {E V : Type} (ds : JInt64 × JInt64)
    (body : RecM E Unit) (r r' : Rec) (e : Error (StrIOError E))
    (h : body { r with depth := r.depth + 1 } = .error e r') :
    lockedAll (recPrims (V := V) ds) (.plain ()) body r =
      .error e { r' with depth := r'.depth - 1 } := by
  simpa only [lockedAll, lockIO, unlockIO, recPrims] using
    g8IoCoreFinallyError
      (fun state : Rec => { state with depth := state.depth + 1 })
      (fun state : Rec => { state with depth := state.depth - 1 })
      body r r' e h

theorem recForLoopAppends {E : Type} (xs : List (RecM E Unit))
    (bs : List (List UInt8)) (h : Forall2 Appends xs bs) (r : Rec) :
    (do for x in xs do x : RecM E Unit) r =
      .ok () { r with bytes := r.bytes ++ bs.flatten } := by
  exact g8IoCoreForLoopAppends
    (fun state : Rec => fun bytes => { state with bytes := state.bytes ++ bytes })
    (by intro state; cases state; simp only [List.append_nil])
    (by intro state left right; simp only [List.append_assoc])
    xs bs h r

theorem recForLoopThrows {E : Type} (pre post : List (RecM E Unit))
    (bs : List (List UInt8)) (bad : RecM E Unit) (e : Error (StrIOError E))
    (h : Forall2 Appends pre bs) (hb : ThrowsAt bad e) (r : Rec) :
    (do for x in pre ++ bad :: post do x : RecM E Unit) r =
      .error e { r with bytes := r.bytes ++ bs.flatten } := by
  exact g8IoCoreForLoopThrows
    (fun state : Rec => fun bytes => { state with bytes := state.bytes ++ bytes })
    (by intro state; cases state; simp only [List.append_nil])
    (by intro state left right; simp only [List.append_assoc])
    pre post bs bad e h hb r

theorem recPrintValuesAppends {E V : Type} (ds : JInt64 × JInt64)
    (xs : List (RecM E Unit)) (bs : List (List UInt8))
    (h : Forall2 Appends xs bs) (r : Rec) :
    printValues (recPrims (V := V) ds) (.plain ()) xs r =
      .ok () { r with bytes := r.bytes ++ bs.flatten } := by
  have hloop := recForLoopAppends xs bs h { r with depth := r.depth + 1 }
  have hlocked := recLockedOk (V := V) ds _ r _ hloop
  simpa only [printValues, Int.add_sub_cancel] using hlocked

theorem recForall2Append {α β : Type} (R : α → β → Prop)
    (xs xs' : List α) (ys ys' : List β)
    (h : Forall2 R xs ys) (h' : Forall2 R xs' ys') :
    Forall2 R (xs ++ xs') (ys ++ ys') := by
  exact g8IoCoreForall2Append R xs xs' ys ys' h h'


end JuliaLean.Derived.Topic8.Group8

namespace JuliaLean.Derived.Topic8.Group8
open JuliaLean JuliaLean.base JuliaLean.base.show JuliaLean.base.strings.io
open JuliaLean.Proofs.base.strings.io

 theorem g8IoLitSingleton (c : Char) :
    JuliaLean.base.show.lit (String.singleton c) = String.utf8EncodeChar c := by
  simp only [JuliaLean.base.show.lit, String.toUTF8_eq_toByteArray, g8IoByteList,
    String.toByteArray_singleton, List.utf8Encode_singleton, List.toList_data_toByteArray]

 theorem recNewlineAppends {E V : Type} (ds : JInt64 × JInt64) :
    Appends (printStr (recPrims (E := E) (V := V) ds) (.plain ()) "\n") [10] := by
  intro r
  have hnl : JuliaLean.base.show.lit "\n" = ([10] : List UInt8) := by
    change JuliaLean.base.show.lit (String.singleton '\n') = [10]
    rw [g8IoLitSingleton]
    rfl
  simp only [printStr, write, recPrims, modify, MonadState.modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet, hnl]

 theorem ShowcovStringsPrintLocking_proven : JuliaLean.Proofs.base.strings.io.PrintLocking := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E V X ds showX x r r' h
    exact recLockedOk ds (showX (.plain ()) x) r r' h
  · intro E V X ds showX x r r' e h
    exact recLockedError ds (showX (.plain ()) x) r r' e h
  · intro E V ds xs bs r h
    refine ⟨recPrintValuesAppends (E := E) (V := V) ds xs bs h r, ?_⟩
    have hn : Forall2 Appends [printStr (recPrims (E := E) (V := V) ds) (.plain ()) "\n"] [[10]] := by
      refine ⟨rfl, ?_⟩
      intro p hp
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hp
      subst p
      exact recNewlineAppends (E := E) (V := V) ds
    have ha := recForall2Append Appends xs _ bs _ h hn
    have hout := recPrintValuesAppends (E := E) (V := V) ds _ _ ha r
    simpa only [printlnValues, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc] using hout
  · intro E V ds pre post bs bad e r h hb
    have hloop := recForLoopThrows pre post bs bad e h hb { r with depth := r.depth + 1 }
    have hlocked := recLockedError (V := V) ds _ r _ e hloop
    simpa only [printValues, Int.add_sub_cancel] using hlocked

end JuliaLean.Derived.Topic8.Group8

namespace JuliaLean.Proofs.base.strings.io.StringOutput

open JuliaLean JuliaLean.base JuliaLean.base.show JuliaLean.base.strings.io
open JuliaLean.Proofs.base.strings.io
open JuliaLean.Proofs.base.int

private theorem addWrap (a b : Int) :
    JuliaLean.base.int.add (JInt.wrap .i64 a) (JInt.wrap .i64 b) =
      JInt.wrap .i64 (a + b) := by
  apply Subtype.ext
  simp only [JuliaLean.base.int.add, add_int_val, JInt.wrap,
    wrapInt_add_left, wrapInt_add_right]

private theorem byteLoop {E V : Type} (ds : JInt64 × JInt64)
    (bytes : List UInt8) (n : Int) (r : Rec) :
    (do
      let mut count := JInt.wrap .i64 n
      for b in bytes do
        count := JuliaLean.base.int.add count
          (← writeByteIO (recCharIO (E := E) (V := V) ds) (.plain ()) b)
      pure count : RecM E JInt64) r =
      .ok (JInt.wrap .i64 (n + bytes.length))
        { r with bytes := r.bytes ++ bytes } := by
  induction bytes generalizing n r with
  | nil =>
    simp only [List.forIn_nil, List.length_nil,
      Int.ofNat_zero, Int.add_zero, List.append_nil, Pure.pure] <;> rfl
  | cons b bytes ih =>
    simp only [List.forIn_cons, writeByteIO, recCharIO, recPrims,
      modify, MonadState.modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
      JuliaLean.base.int.lit]
    rw [addWrap]
    simpa only [List.length_cons, Int.natCast_add, Int.ofNat_one, List.cons_append,
      List.singleton_append, List.nil_append, List.append_assoc, Int.add_assoc, Int.add_comm 1,
      writeByteIO, recCharIO, recPrims, modify, MonadState.modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, Bind.bind, EStateM.bind,
      Pure.pure, EStateM.pure, JuliaLean.base.int.lit] using
      ih (n + 1) { r with bytes := r.bytes ++ [b] }

private theorem writeCharRun {E V : Type} (ds : JInt64 × JInt64)
    (c : JChar) (r : Rec) :
    writeChar (recCharIO (E := E) (V := V) ds) (.plain ()) c r =
      .ok (JInt.wrap .i64 (charUtf8Bytes c).length)
        { r with bytes := r.bytes ++ charUtf8Bytes c } := by
  simpa only [writeChar, JuliaLean.base.int.lit, Int.zero_add] using
    byteLoop (E := E) (V := V) ds (charUtf8Bytes c) 0 r

private theorem printCharRun {E V : Type} (ds : JInt64 × JInt64)
    (c : JChar) (r : Rec) :
    printChar (recCharIO (E := E) (V := V) ds) (.plain ()) c r =
      .ok () { r with bytes := r.bytes ++ charUtf8Bytes c } := by
  simp only [printChar, Bind.bind, EStateM.bind, writeCharRun,
    Pure.pure, EStateM.pure]

private def Pending {S R CU CT E : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (s : S) : Option (JChar × Index) → List JChar → Prop
  | none, [] => True
  | some (c, i), d :: cs => c = d ∧ IterFrom ops s i cs
  | _, _ => False

private theorem foldRun {S R CU CT E β : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E) (s : S)
    (body : JChar → β → RecM E (ForInStep β)) (nextValue : JChar → β → β)
    (hbody : ∀ c b r, body c b r =
      .ok (.yield (nextValue c b)) { r with bytes := r.bytes ++ charUtf8Bytes c })
    (cs : List JChar) (fuel : Nat) (next : Option (JChar × Index)) (b : β)
    (r : Rec) (hf : cs.length ≤ fuel) (hn : Pending ops s next cs) :
    foldCharsLoop ops s body fuel next b r =
      .ok (cs.foldl (fun b c => nextValue c b) b)
        { r with bytes := r.bytes ++ charBytes cs } := by
  induction cs generalizing fuel next b r with
  | nil =>
    cases next with
    | none => simp only [foldCharsLoop, List.foldl_nil, charBytes,
        List.map_nil, List.flatten_nil, List.append_nil]; rfl
    | some pair => exact False.elim hn
  | cons c cs ih =>
    cases next with
    | none => exact False.elim hn
    | some pair =>
      rcases pair with ⟨d, i⟩
      obtain ⟨hcd, hn⟩ := hn
      subst d
      cases fuel with
      | zero => simp only [List.length_cons] at hf; omega
      | succ fuel =>
        have hf' : cs.length ≤ fuel := by simp only [List.length_cons] at hf; omega
        cases cs with
        | nil =>
          simp only [IterFrom] at hn
          simp only [foldCharsLoop, Bind.bind, EStateM.bind, hbody, hn, ofString,
            Pure.pure, EStateM.pure, List.foldl_cons, List.foldl_nil,
            charBytes, List.map_cons, List.map_nil, List.flatten_cons,
            List.flatten_nil, List.append_nil]
        | cons e es =>
          obtain ⟨k, hk, ht⟩ := hn
          have hi := ih fuel (some (e, k)) (nextValue c b)
            { r with bytes := r.bytes ++ charUtf8Bytes c } hf' ⟨rfl, ht⟩
          simp only [foldCharsLoop, Bind.bind, EStateM.bind, hbody, hk, ofString,
            Pure.pure, EStateM.pure]
          simpa only [List.foldl_cons, charBytes, List.map_cons,
            List.flatten_cons, List.append_assoc] using hi

private theorem abstractPrintRun {S R CU CT E V : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (s : S) (cs : List JChar) (r : Rec)
    (h : IterYields ops s cs) :
    printAbstractString ops (recCharIO (E := E) (V := V) ds) (.plain ()) s r =
      .ok () { r with bytes := r.bytes ++ charBytes cs } := by
  rcases h with ⟨hf, hi⟩
  have hb : ∀ c (_ : Unit) r,
      (do printChar (recCharIO (E := E) (V := V) ds) (.plain ()) c
          pure (.yield ()) : RecM E (ForInStep Unit)) r =
        .ok (.yield ()) { r with bytes := r.bytes ++ charUtf8Bytes c } := by
    intro c b r
    simp only [Bind.bind, EStateM.bind, printCharRun, Pure.pure, EStateM.pure]
  cases cs with
  | nil =>
    simp only [printAbstractString, foldChars, hi, ofString, Bind.bind,
      EStateM.bind, Pure.pure, EStateM.pure, foldCharsLoop, charBytes,
      List.map_nil, List.flatten_nil, List.append_nil]
  | cons c cs =>
    obtain ⟨i, hi, ht⟩ := hi
    simp only [printAbstractString, foldChars, hi, ofString, Bind.bind,
      EStateM.bind, Pure.pure, EStateM.pure]
    have hfold := foldRun ops s _ (fun _ _ => ()) hb (c :: cs)
      (ops.iterationBound s) (some (c, i)) () r hf ⟨rfl, ht⟩
    have hu : (c :: cs).foldl (fun (_ : Unit) (_ : JChar) => ()) () = () :=
      Subsingleton.elim _ _
    simpa only [hu, Bind.bind, Pure.pure] using hfold

private theorem countFold (cs : List JChar) (n : Int) :
    cs.foldl (fun acc c => JuliaLean.base.int.add acc
      (JInt.wrap .i64 (charUtf8Bytes c).length)) (JInt.wrap .i64 n) =
      JInt.wrap .i64 (n + (charBytes cs).length) := by
  induction cs generalizing n with
  | nil => simp [charBytes]
  | cons c cs ih =>
    simp only [List.foldl_cons, addWrap, ih, charBytes, List.map_cons,
      List.flatten_cons, List.length_append, Int.natCast_add, Int.add_assoc]

private theorem abstractWriteRun {S R CU CT E V : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (s : S) (cs : List JChar) (r : Rec)
    (h : IterYields ops s cs) :
    writeAbstractString ops (recCharIO (E := E) (V := V) ds) (.plain ()) s r =
      .ok (JInt.wrap .i64 (charBytes cs).length)
        { r with bytes := r.bytes ++ charBytes cs } := by
  rcases h with ⟨hf, hi⟩
  have hb : ∀ c b r,
      (do pure (.yield (JuliaLean.base.int.add b
          (← writeChar (recCharIO (E := E) (V := V) ds) (.plain ()) c))) :
          RecM E (ForInStep JInt64)) r =
        .ok (.yield (JuliaLean.base.int.add b
          (JInt.wrap .i64 (charUtf8Bytes c).length)))
          { r with bytes := r.bytes ++ charUtf8Bytes c } := by
    intro c b r
    simp only [Bind.bind, EStateM.bind, writeCharRun, Pure.pure, EStateM.pure]
  cases cs with
  | nil =>
    simp only [writeAbstractString, foldChars, hi, ofString, Bind.bind,
      EStateM.bind, Pure.pure, EStateM.pure, foldCharsLoop, charBytes,
      List.map_nil, List.flatten_nil, List.append_nil, List.length_nil,
      JuliaLean.base.int.lit, Int.ofNat_zero]
  | cons c cs =>
    obtain ⟨i, hi, ht⟩ := hi
    simp only [writeAbstractString, foldChars, hi, ofString, Bind.bind,
      EStateM.bind, Pure.pure, EStateM.pure]
    have hfold := foldRun ops s _ (fun c b => JuliaLean.base.int.add b
      (JInt.wrap .i64 (charUtf8Bytes c).length)) hb (c :: cs)
      (ops.iterationBound s) (some (c, i)) (JInt.wrap .i64 0) r hf ⟨rfl, ht⟩
    simpa only [countFold, Int.zero_add, JuliaLean.base.int.lit,
      Bind.bind, Pure.pure] using hfold

private theorem concreteRun {E S : Type} (pointer : S → List UInt8)
    (size : S → JInt64) (s : S) (n : Nat) (r : Rec)
    (hn : (JInt.wrap .u64 (size s).val).val.toNat = n) :
    printConcreteString (recUnsafeWrite (E := E)) (fun x => pure (pointer x))
      size () s r =
      .ok () { r with bytes := r.bytes ++ (pointer s).take n } := by
  simp only [printConcreteString, writeConcreteString, recUnsafeWrite,
    Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, modify,
    MonadState.modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, hn]

theorem StringWrites_proven : StringWrites := by
  intro S R CU CT E V ops ds s cs r h
  refine ⟨abstractPrintRun ops ds s cs r h, abstractWriteRun ops ds s cs r h, ?_, ?_⟩
  · intro str
    have hl := str.small
    have hi : wrapInt .i64 (str.bytes.length : Int) = str.bytes.length :=
      wrapInt_of_inRange _ _ (by
        simp only [IntTy.min, IntTy.max, IntTy.bits, IntTy.signed]
        omega)
    have hu : wrapInt .u64 (str.bytes.length : Int) = str.bytes.length :=
      wrapInt_of_inRange _ _ (by
        simp only [IntTy.min, IntTy.max, IntTy.bits, IntTy.signed]
        omega)
    have hn : (JInt.wrap .u64 (sizeofJString str).val).val.toNat =
        str.bytes.length := by
      simp only [sizeofJString, JInt.wrap, Int.ofNat_eq_natCast, hi, hu,
        Int.toNat_natCast]
    simpa only [printConcreteString, writeConcreteString, pointerStringPure,
      purePointerOps, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
      List.take_length] using
      concreteRun (E := E) (fun str : JString => str.bytes) sizeofJString
        str str.bytes.length r hn
  · intro sub ho hn
    have hsize : (sizeofJSubString sub).val = sub.ncodeunits.val := by
      simp only [sizeofJSubString, JuliaLean.base.int.mul, mul_int_val,
        JuliaLean.base.int.lit, JInt.wrap]
      have hone : wrapInt .i64 1 = 1 := by decide
      rw [hone, Int.mul_one, wrapInt_val]
    have hu : wrapInt .u64 sub.ncodeunits.val = sub.ncodeunits.val :=
      wrapInt_of_inRange .u64 sub.ncodeunits.val (by
        have hp : sub.ncodeunits.val ≤ 9223372036854775807 := by
          simpa [IntTy.max, IntTy.bits, IntTy.signed] using sub.ncodeunits.property.2
        change 0 ≤ sub.ncodeunits.val ∧ sub.ncodeunits.val ≤ 18446744073709551615
        exact ⟨hn, by omega⟩)
    have hcount : (JInt.wrap .u64 (sizeofJSubString sub).val).val.toNat =
        sub.ncodeunits.val.toNat := by
      simp only [JInt.wrap, hsize, hu]
    simpa only [printConcreteString, writeConcreteString, pointerSubStringPure,
      JuliaLean.base.strings.substring.pointerSubString, purePointerOps,
      Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] using
      concreteRun (E := E) (fun sub : JuliaLean.base.strings.substring.SubString JString =>
        sub.string.bytes.drop sub.offset.val.toNat) sizeofJSubString sub
        sub.ncodeunits.val.toNat r hcount

private def prefixRec (pre : List UInt8) (r : Rec) : Rec :=
  { r with bytes := pre ++ r.bytes }

private def prefixResult {E α : Type} (pre : List UInt8) :
    EStateM.Result (Error (StrIOError E)) Rec α →
      EStateM.Result (Error (StrIOError E)) Rec α
  | .ok value r => .ok value (prefixRec pre r)
  | .error error r => .error error (prefixRec pre r)

private def Prefix {E α : Type} (action : RecM E α) : Prop :=
  ∀ r pre, action (prefixRec pre r) = prefixResult pre (action r)

private theorem prefixPure {E α : Type} (x : α) : Prefix (pure x : RecM E α) := by
  intro r pre
  rfl

private theorem prefixBind {E α β : Type} (a : RecM E α) (b : α → RecM E β)
    (ha : Prefix a) (hb : ∀ x, Prefix (b x)) : Prefix (a >>= b) := by
  unfold Prefix at ha
  intro r pre
  simp only [Bind.bind, EStateM.bind, ha]
  cases h : a r with
  | ok value state => exact hb value state pre
  | error error state => rfl

private theorem prefixModify {E : Type} (f : Rec → Rec)
    (hf : ∀ r pre, f (prefixRec pre r) = prefixRec pre (f r)) :
    Prefix (modify f : RecM E Unit) := by
  intro r pre
  simp only [modify, MonadState.modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  change EStateM.Result.ok () (f (prefixRec pre r)) =
    EStateM.Result.ok () (prefixRec pre (f r))
  rw [hf]

private theorem prefixThrowShow {E α : Type} (error : ShowError) :
    Prefix (throwShow error : RecM E α) := by
  intro r pre
  rfl

private theorem prefixThrowString {E α : Type} (error : StrIOError E) :
    Prefix (throwThe (StrIOError E) error : RecM E α) := by
  intro r pre
  rfl

private theorem prefixOfString {E α : Type} (value : Except E α) :
    Prefix (ofString value : RecM E α) := by
  cases value with
  | ok value => exact prefixPure value
  | error error => exact prefixThrowString (.string error)

private theorem prefixOfJl {E α : Type} (value : Jl α) :
    Prefix (ofJl value : RecM E α) := by
  cases value with
  | ok value => exact prefixPure value
  | error error => exact prefixThrowShow (.jl error)

private theorem prefixOfUnicode {E α : Type}
    (value : JuliaLean.base.strings.unicode.UResult α) :
    Prefix (ofUnicode (E := E) value : RecM E α) := by
  cases value with
  | ok value => exact prefixPure value
  | error error => exact prefixThrowString (.unicode error)

private theorem prefixForIn {E α β : Type} (xs : List α) (init : β)
    (body : α → β → RecM E (ForInStep β))
    (hb : ∀ x ∈ xs, ∀ b, Prefix (body x b)) :
    Prefix (forIn xs init body) := by
  induction xs generalizing init with
  | nil => exact prefixPure init
  | cons x xs ih =>
    simp only [List.forIn_cons]
    apply prefixBind _ _ (hb x List.mem_cons_self init)
    intro step
    cases step with
    | done b => exact prefixPure b
    | yield b =>
      exact ih b (fun y hy v => hb y (List.mem_cons_of_mem x hy) v)

private theorem prefixFinally {E α : Type} (action : RecM E α)
    (cleanup : RecM E Unit) (ha : Prefix action) (hc : Prefix cleanup) :
    Prefix (tryFinally action cleanup) := by
  unfold Prefix at ha hc
  intro r pre
  simp only [tryFinally, MonadFinally.tryFinally', Functor.map, EStateM.map]
  rw [ha]
  cases h : action r with
  | ok value state =>
    simp only [prefixResult]
    rw [hc]
    cases cleanup state <;> rfl
  | error error state =>
    simp only [prefixResult]
    rw [hc]
    cases cleanup state <;> rfl

private theorem prefixWrite {E V : Type} (ds : JInt64 × JInt64) (bytes : List UInt8) :
    Prefix (printBytes (recPrims (E := E) (V := V) ds) (.plain ()) bytes) := by
  apply prefixModify
  intro r pre
  simp only [prefixRec, List.append_assoc]

private theorem prefixPrintChar {E V : Type} (ds : JInt64 × JInt64) (c : JChar) :
    Prefix (printChar (recCharIO (E := E) (V := V) ds) (.plain ()) c) := by
  intro r pre
  simp only [printCharRun, prefixResult, prefixRec, List.append_assoc]

private theorem prefixPrintValues {E V : Type} (ds : JInt64 × JInt64)
    (actions : List (RecM E Unit)) (ha : ∀ a ∈ actions, Prefix a) :
    Prefix (printValues (recPrims (E := E) (V := V) ds) (.plain ()) actions) := by
  unfold printValues lockedAll
  apply prefixBind
  · apply prefixModify
    intro r pre
    rfl
  intro _
  apply prefixFinally
  · apply prefixBind
    · apply prefixForIn
      intro action haction _
      apply prefixBind _ _ (ha action haction)
      intro _
      exact prefixPure _
    intro _
    exact prefixPure _
  · apply prefixModify
    intro r pre
    rfl

private theorem prefixPair {E V : Type} (ds : JInt64 × JInt64)
    (a b : RecM E Unit) (ha : Prefix a) (hb : Prefix b) :
    Prefix (printValues (recPrims (E := E) (V := V) ds) (.plain ()) [a, b]) := by
  apply prefixPrintValues
  intro action h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl
  · exact ha
  · exact hb

private theorem prefixBits {E : Type}
    (digits : JuliaLean.base.intfuncs.DigitCallees) {u : IntTy}
    (n : JInt u) (base pad : JInt64) :
    Prefix (show.stringBits digits n base pad : RecM E Bytes) := by
  unfold show.stringBits
  apply prefixBind _ _ (prefixOfJl _)
  intro _
  exact prefixPure _

private theorem prefixHex {E : Type}
    (digits : JuliaLean.base.intfuncs.DigitCallees) (c : JChar) (pad : Nat) :
    Prefix (hexCodepoint (E := E) digits c pad : RecM E Bytes) := by
  unfold hexCodepoint ofChar
  apply prefixBind _ _ (prefixOfUnicode (E := E) _)
  intro _
  exact prefixBits _ _ _ _

private theorem prefixControl {E : Type} (c : JChar) :
    Prefix (controlLetter (E := E) c : RecM E JChar) := by
  unfold controlLetter ofChar
  apply prefixBind _ _ (prefixOfUnicode (E := E) _)
  intro u
  split
  · exact prefixPure _
  · exact prefixThrowShow _

private theorem prefixEscapePrefixed {E V : Type} (ds : JInt64 × JInt64)
    (pre : String) (bytes : Bytes) :
    Prefix (printEscapePrefixed (recCharIO (E := E) (V := V) ds)
      (.plain ()) pre bytes) := by
  exact prefixPair ds _ _ (prefixWrite ds _) (prefixWrite ds _)

private theorem prefixPopfirst {E S R CU CT : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E) (s : S)
    (a : Stateful) :
    Prefix (popfirst (stringStep (m := RecM E) ops s) a) := by
  rcases a with ⟨fuel, next⟩
  cases next with
  | none => exact prefixPure _
  | some pair =>
    rcases pair with ⟨c, i⟩
    cases fuel with
    | zero => exact prefixPure _
    | succ fuel =>
      apply prefixBind _ _ (prefixOfString _)
      intro _
      exact prefixPure _

private theorem prefixEscapeLoop {S R CU CT E V : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (P : JuliaLean.base.strings.unicode.Utf8proc)
    (digits : JuliaLean.base.intfuncs.DigitCallees) (s : S)
    (esc keep : List JChar) (ascii fullhex : Bool) (passes : Nat) (a : Stateful) :
    Prefix (escapeLoop (E := E) (stringStep ops s)
      (recCharIO (E := E) (V := V) ds) P digits (.plain ()) esc keep ascii fullhex passes a) := by
  induction passes generalizing a with
  | zero => exact prefixPure _
  | succ passes ih =>
    rw [escapeLoop]
    apply prefixBind _ _ (prefixPopfirst ops s a)
    intro popped
    cases popped with
    | none => exact prefixPure _
    | some pair =>
      rcases pair with ⟨c, next⟩
      dsimp only
      split
      · apply prefixBind _ _ (prefixPair ds _ _
          (prefixPrintChar ds (asciiLit 0x5c)) (prefixPrintChar ds c))
        intro _
        exact ih next
      · split
        · apply prefixBind _ _ (prefixPrintChar ds c)
          intro _
          exact ih next
        · split
          · split
            · apply prefixBind _ _ (prefixWrite ds _)
              intro _
              exact ih next
            · split
              · apply prefixBind _ _ (prefixWrite ds _)
                intro _
                exact ih next
              · split
                · apply prefixBind _ _ (prefixWrite ds _)
                  intro _
                  exact ih next
                · split
                  · apply prefixBind _ _ (prefixControl (E := E) c)
                    intro letter
                    apply prefixBind _ _ (prefixPair ds _ _
                      (prefixPrintChar ds (asciiLit 0x5c)) (prefixPrintChar ds letter))
                    intro _
                    exact ih next
                  · apply prefixBind _ _ (prefixOfUnicode (E := E) _)
                    intro printable
                    split
                    · apply prefixBind _ _ (prefixPrintChar ds c)
                      intro _
                      exact ih next
                    · apply prefixBind _ _ (prefixHex (E := E) digits c 2)
                      intro bytes
                      apply prefixBind _ _ (prefixEscapePrefixed ds "\\x" bytes)
                      intro _
                      exact ih next
          · split
            · apply prefixBind _ _ (prefixOfUnicode (E := E) _)
              intro printable
              split
              · apply prefixBind _ _ (prefixPrintChar ds c)
                intro _
                exact ih next
              · split
                · apply prefixBind _ _ (prefixHex (E := E) digits c 2)
                  intro bytes
                  apply prefixBind _ _ (prefixEscapePrefixed ds "\\x" bytes)
                  intro _
                  exact ih next
                · split
                  · apply prefixBind _ _ (prefixHex (E := E) digits c _)
                    intro bytes
                    apply prefixBind _ _ (prefixEscapePrefixed ds "\\u" bytes)
                    intro _
                    exact ih next
                  · apply prefixBind _ _ (prefixHex (E := E) digits c _)
                    intro bytes
                    apply prefixBind _ _ (prefixEscapePrefixed ds "\\U" bytes)
                    intro _
                    exact ih next
            · apply prefixBind
              · apply prefixForIn
                intro byte hbyte accumulator
                apply prefixBind _ _ (prefixBits (E := E) digits _ _ _)
                intro bytes
                apply prefixBind _ _ (prefixEscapePrefixed ds "\\x" bytes)
                intro _
                exact prefixPure _
              intro _
              exact ih next

private theorem prefixEscape {S R CU CT E V : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (P : JuliaLean.base.strings.unicode.Utf8proc)
    (digits : JuliaLean.base.intfuncs.DigitCallees) (s : S) :
    Prefix (escapeStringIO ops (recCharIO (E := E) (V := V) ds)
      P digits (.plain ()) s [asciiLit 0x22, asciiLit 0x24] [] false false) := by
  unfold escapeStringIO statefulOf
  apply prefixBind
  · apply prefixBind _ _ (prefixOfString _)
    intro _
    exact prefixPure _
  intro a
  exact prefixEscapeLoop ops ds P digits s _ _ _ _ _ a

private theorem quotedCompose {S R CU CT E V : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (P : JuliaLean.base.strings.unicode.Utf8proc)
    (digits : JuliaLean.base.intfuncs.DigitCallees) (s : S) (r r' : Rec)
    (h : escapeStringIO ops (recCharIO (E := E) (V := V) ds) P digits (.plain ()) s
      [ascii 0x22, ascii 0x24] [] false false { r with bytes := [] } = .ok () r') :
    printQuoted ops (recCharIO (E := E) (V := V) ds) P digits (.plain ()) s r =
      .ok () { r' with bytes := r.bytes ++ [0x22] ++ r'.bytes ++ [0x22] } := by
  have hp := prefixEscape (V := V) ops ds P digits s
    { r with bytes := [] } (r.bytes ++ [0x22])
  have hq : charUtf8Bytes (asciiLit 0x22) = [0x22] := by decide
  have hchars : [ascii 0x22, ascii 0x24] = [asciiLit 0x22, asciiLit 0x24] := by decide
  simp only [hchars] at h
  simp only [prefixRec, List.append_nil] at hp
  have he := hp.trans (congrArg (prefixResult (r.bytes ++ [0x22])) h)
  simp only [printQuoted, Bind.bind, EStateM.bind, printCharRun, hq, he,
    prefixResult, prefixRec]

private theorem singletonEscaped {S R CU CT E V : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (P : JuliaLean.base.strings.unicode.Utf8proc)
    (s : S) (q : Nat) (r : Rec) (hq : q = 0x22 ∨ q = 0x24)
    (h : IterYields ops s [ascii q]) :
    escapeStringIO ops (recCharIO (E := E) (V := V) ds) P
      JuliaLean.Proofs.base.intfuncs.exactDigitCallees (.plain ()) s
      [ascii 0x22, ascii 0x24] [] false false r =
        .ok () { r with bytes := r.bytes ++ [0x5c, q.toUInt8] } := by
  rcases h with ⟨hf, i, hi, ht⟩
  have hn : ops.iterationBound s ≠ 0 := by simp only [List.length_cons, List.length_nil] at hf; omega
  obtain ⟨fuel, hbound⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hback : charUtf8Bytes (asciiLit 0x5c) = [0x5c] := by decide
  have hbytes : charUtf8Bytes (ascii q) = [q.toUInt8] := by
    rcases hq with rfl | rfl <;> decide
  have hcontains : [ascii 0x22, ascii 0x24].contains (ascii q) = true := by
    rcases hq with rfl | rfl <;> decide
  have hout : ∀ state : Rec,
      printValues (recPrims (E := E) (V := V) ds) (.plain ())
        [printChar (recCharIO (E := E) (V := V) ds) (.plain ()) (asciiLit 0x5c),
         printChar (recCharIO (E := E) (V := V) ds) (.plain ()) (ascii q)] state =
          .ok () { state with bytes := state.bytes ++ [0x5c, q.toUInt8] } := by
    intro state
    apply JuliaLean.Derived.Topic8.Group8.recPrintValuesAppends
      (bs := [[0x5c], [q.toUInt8]])
    constructor
    · rfl
    intro pair hp
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
      List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · intro state
      simpa only [hback] using printCharRun (E := E) (V := V) ds (asciiLit 0x5c) state
    · intro state
      simpa only [hbytes] using printCharRun (E := E) (V := V) ds (ascii q) state
  simp only [IterFrom] at ht
  simp only [escapeStringIO, statefulOf, hi, ofString, hbound, Bind.bind, EStateM.bind,
    Pure.pure, EStateM.pure, escapeLoop, popfirst, stringStep, ht,
    hcontains, ite_true]
  have hout' : printValues (recCharIO (E := E) (V := V) ds).prims (.plain ())
      [printChar (recCharIO (E := E) (V := V) ds) (.plain ()) (asciiLit 0x5c),
       printChar (recCharIO (E := E) (V := V) ds) (.plain ()) (ascii q)] r =
        .ok () { r with bytes := r.bytes ++ [0x5c, q.toUInt8] } := by
    change printValues (recPrims (E := E) (V := V) ds) (.plain ()) _ r = _
    exact hout r
  rw [hout']

theorem QuotedString_proven : QuotedString := by
  constructor
  · intro S R CU CT E V ops ds P digits s r r' h
    exact quotedCompose ops ds P digits s r r' h
  · intro S R CU CT E V ops ds P s q r hq h
    have hescape := singletonEscaped (V := V) ops ds P s q { r with bytes := [] } hq h
    have hquoted := quotedCompose (V := V) ops ds P
      JuliaLean.Proofs.base.intfuncs.exactDigitCallees s r _ hescape
    simpa only [List.nil_append, List.append_assoc, List.cons_append] using hquoted

end JuliaLean.Proofs.base.strings.io.StringOutput

namespace JuliaLean.Proofs.base.strings.io.OpenBatch

open JuliaLean JuliaLean.base JuliaLean.base.show JuliaLean.base.strings.io
open JuliaLean.Proofs.base.strings.io JuliaLean.Proofs.base.int

private def unusedContextOps : AnyOps Unit Unit where
  ofBool _ := ()
  asBool _ := none
  ofType _ := ()
  asType _ := none
  asDims _ := none
  egal _ _ := true

private def unusedStringRuntime : JuliaLean.base.strings.search.StringRuntime where
  toCsize n := .ok n.val.toNat
  allocateString _ := .error (.jl (.methodError "allocateString"))
  preserve _ _ f := f ()
  unsafeCopyTo _ _ _ s := s

private def witnessUnicode : JuliaLean.base.strings.unicode.Utf8proc where
  toupper := id
  tolower := id
  totitle := id
  category _ := 0
  categoryString _ := ""
  categoryAbbrev _ := ""
  islower _ := 0
  isupper _ := 0
  charwidth _ := 1
  graphemeBreak _ _ := true
  graphemeBreakStateful state _ _ := (true, state)

private theorem stringExt {s t : JString} (h : s.bytes = t.bytes) : s = t := by
  cases s
  cases t
  cases h
  rfl

private theorem stagedSprintNone {E V Ty Args R Hint : Type}
    (conversion : JuliaLean.base.iobuffer.IntegerConversions Hint)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (hint : Hint)
    (printer : JIO Unit V → Args → BufferShowM E R) (args : Args)
    (initial after final : JuliaLean.base.iobuffer.BufferState)
    (result : R) (bytes : List UInt8)
    (hnew : newBufferState conversion (some hint) = .ok initial)
    (hprint : printer (.plain ()) args initial = .ok result after)
    (htake : JuliaLean.base.iobuffer.takestring after = .ok bytes final) :
    sprintIOBuffer conversion ds a .none hint printer args = .ok ⟨bytes⟩ := by
  simp only [sprintIOBuffer, hnew, Except.mapError, Bind.bind, Except.bind,
    sprintContext, Pure.pure, EStateM.pure, EStateM.bind, hprint, liftBuffer,
    htake, Except.pure]

private abbrev NativeE := JuliaLean.base.strings.search.NativeError
private abbrev NativeB (A : Type) := BufferShowM (StrIOError NativeE) A

private theorem g8IoByteList (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  exact JuliaLean.Derived.Topic8.Group8.g8IoByteList bytes

private theorem litAppend (a b : String) : show.lit (a ++ b) = show.lit a ++ show.lit b := by
  simp only [show.lit, String.toUTF8_eq_toByteArray, String.toByteArray_append,
    g8IoByteList, ByteArray.toList_data_append]

private def capacityPrinter (io : JIO Unit Unit) (_ : Unit) : BufferShowM Empty Unit :=
  fun st => if st.data.isEmpty then
    bufferBytes (JuliaLean.base.iobuffer.i 0, JuliaLean.base.iobuffer.i 0) [0x61] io st
  else .ok () st

private theorem zeroHintOutput :
    sprintIOBuffer (JuliaLean.base.iobuffer.bitsConversions .i64)
      (JuliaLean.base.iobuffer.i 0, JuliaLean.base.iobuffer.i 0)
      unusedContextOps .none (JuliaLean.base.iobuffer.i 0) capacityPrinter () =
        .ok ⟨[0x61]⟩ := by
  let ds := (JuliaLean.base.iobuffer.i 0, JuliaLean.base.iobuffer.i 0)
  obtain ⟨init, state, final, hnew, hempty, hwrite, htake⟩ :
      ∃ init state final : JuliaLean.base.iobuffer.BufferState,
        newBufferState (JuliaLean.base.iobuffer.bitsConversions .i64)
          (some (JuliaLean.base.iobuffer.i 0)) = .ok init ∧
        init.data.isEmpty = true ∧
        JuliaLean.base.iobuffer.unsafeWrite [0x61] init =
          .ok (JuliaLean.base.iobuffer.i 1) state ∧
        JuliaLean.base.iobuffer.takestring state = .ok [0x61] final :=
    ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  apply stagedSprintNone _ ds unusedContextOps _ capacityPrinter () init state final () _ hnew
    _ htake
  unfold capacityPrinter bufferBytes
  rw [ite_eq_left hempty]
  unfold printBytes write bufferPrims writeBufferBytes
  simp only [Bind.bind, EStateM.bind, liftBuffer, hwrite, Pure.pure, EStateM.pure]

private theorem oneHintOutput :
    sprintIOBuffer (JuliaLean.base.iobuffer.bitsConversions .i64)
      (JuliaLean.base.iobuffer.i 0, JuliaLean.base.iobuffer.i 0)
      unusedContextOps .none (JuliaLean.base.iobuffer.i 1) capacityPrinter () =
        .ok ⟨[]⟩ := by
  let ds := (JuliaLean.base.iobuffer.i 0, JuliaLean.base.iobuffer.i 0)
  obtain ⟨init, final, hnew, hempty, htake⟩ :
      ∃ init final : JuliaLean.base.iobuffer.BufferState,
        newBufferState (JuliaLean.base.iobuffer.bitsConversions .i64)
          (some (JuliaLean.base.iobuffer.i 1)) = .ok init ∧
        init.data.isEmpty = false ∧
        JuliaLean.base.iobuffer.takestring init = .ok [] final :=
    ⟨_, _, rfl, rfl, rfl⟩
  apply stagedSprintNone _ ds unusedContextOps _ capacityPrinter () init init final () _ hnew
    _ htake
  unfold capacityPrinter
  have hn : ¬ init.data.isEmpty = true := by rw [hempty]; decide
  rw [ite_eq_right hn] <;> rfl

theorem SizeHintSpec_refuted : ¬ SizeHintSpec := by
  intro h
  have bad := h.1
    (JuliaLean.base.iobuffer.i 0, JuliaLean.base.iobuffer.i 0)
    unusedContextOps capacityPrinter ()
    (JuliaLean.base.iobuffer.i 0) (JuliaLean.base.iobuffer.i 1)
    (by decide) (by decide)
  rw [zeroHintOutput, oneHintOutput] at bad
  cases bad

namespace LimitedWitness

open JuliaLean.base.strings.util

private abbrev i (n : Int) := JuliaLean.base.iobuffer.i n
private abbrev ops := JuliaLean.base.strings.search.stringBasic unusedStringRuntime
private abbrev liftJ (e : JlError) : NativeE := .string (.jl e)
private abbrev stringify (s : JString) : Except NativeE JString := .ok s
private abbrev concat (_ : List (TruncPiece JString (List JChar))) : Except NativeE JString :=
  .error (liftJ (.methodError "concat"))
private abbrev tops := truncOps ops witnessUnicode liftJ stringify stringify concat
private abbrev ds := (i 24, i 80)
private abbrev cio := recCharIO (E := NativeE) (V := Unit) ds
private abbrev digits := JuliaLean.Proofs.base.intfuncs.exactDigitCallees
private def quotes : JString := ⟨List.replicate 82 0x22, by decide⟩
private def maxMarker : JString :=
  ⟨[0x20, 0xe2, 0x8b, 0xaf, 0x20, 0x38, 0x32, 0x30, 0x30, 0x20,
    0x62, 0x79, 0x74, 0x65, 0x73, 0x20, 0xe2, 0x8b, 0xaf, 0x20], by decide⟩
private def marker : List UInt8 :=
  [0x20, 0xe2, 0x8b, 0xaf, 0x20, 0x38, 0x30, 0x20, 0x62, 0x79,
    0x74, 0x65, 0x73, 0x20, 0xe2, 0x8b, 0xaf, 0x20]
private def endpoint : List UInt8 := [0x22, 0x5c, 0x22, 0x22]
private def expected : Rec := ⟨endpoint ++ marker ++ endpoint, 0⟩
private def start : Rec := ⟨[], 0⟩

private def skipText (n : Int) : String := " ⋯ " ++ toString n ++ " " ++ "bytes" ++ " ⋯ "

private theorem maxMarkerBytes : show.lit (skipText 8200) = maxMarker.bytes := by
  unfold skipText
  simp only [litAppend]
  simp only [show.lit, String.toUTF8_eq_toByteArray, g8IoByteList] <;> rfl

private theorem markerBytes : show.lit (skipText 80) = marker := by
  unfold skipText
  simp only [litAppend]
  simp only [show.lit, String.toUTF8_eq_toByteArray, g8IoByteList] <;> rfl

private theorem markerSize : (skipText 80).utf8ByteSize = 18 := by
  have h (s : String) : (show.lit s).length = s.utf8ByteSize := by
    rw [show.lit, String.toUTF8_eq_toByteArray, g8IoByteList, Array.length_toList] <;>
      exact String.size_bytes
  rw [← h, markerBytes] <;> rfl

private theorem nominalCodeunits : ops.ncodeunits quotes = i 82 := rfl
private theorem maxMarkerInput :
    (JuliaLean.base.int.mul (ops.ncodeunits quotes) (JuliaLean.base.int.lit .i64 100)).val = 8200 := by
  rw [nominalCodeunits]
  change (JuliaLean.base.int.mul_int (i 82) (i 100)).val = 8200
  rw [JuliaLean.Proofs.base.int.mul_int_val]
  decide

private theorem quoteWidth : displayCols witnessUnicode expected.bytes = 22 := rfl
private theorem startIndex : ops.lastindex quotes = .ok (i 82) := rfl

private theorem loopNext {S A E : Type} (step : S → Except E (Sum A S))
    {s next : S} {v : A} (h : step s = .ok (.inr next))
    (rest : whileLoop step next = some (.ok v)) :
    whileLoop step s = some (.ok v) := by
  rwa [JuliaLean.base.reduce.whileLoop, h]

private theorem loopDone {S A E : Type} (step : S → Except E (Sum A S))
    {s : S} {v : A} (h : step s = .ok (.inl v)) :
    whileLoop step s = some (.ok v) := by
  rw [JuliaLean.base.reduce.whileLoop, h]

private theorem checkQuotes : checkTextwidth tops quotes 18 = some (.ok false) := by
  change checkTextwidthLoop tops.iterateAt tops.textwidthChar quotes 18
    (ascii 0x22) (i 2) (i 0) = _
  unfold checkTextwidthLoop
  refine loopNext _ (next := (i 1, ascii 0x22, i 3)) rfl ?_
  refine loopNext _ (next := (i 2, ascii 0x22, i 4)) rfl ?_
  refine loopNext _ (next := (i 3, ascii 0x22, i 5)) rfl ?_
  refine loopNext _ (next := (i 4, ascii 0x22, i 6)) rfl ?_
  refine loopNext _ (next := (i 5, ascii 0x22, i 7)) rfl ?_
  refine loopNext _ (next := (i 6, ascii 0x22, i 8)) rfl ?_
  refine loopNext _ (next := (i 7, ascii 0x22, i 9)) rfl ?_
  refine loopNext _ (next := (i 8, ascii 0x22, i 10)) rfl ?_
  refine loopNext _ (next := (i 9, ascii 0x22, i 11)) rfl ?_
  refine loopNext _ (next := (i 10, ascii 0x22, i 12)) rfl ?_
  refine loopNext _ (next := (i 11, ascii 0x22, i 13)) rfl ?_
  refine loopNext _ (next := (i 12, ascii 0x22, i 14)) rfl ?_
  refine loopNext _ (next := (i 13, ascii 0x22, i 15)) rfl ?_
  refine loopNext _ (next := (i 14, ascii 0x22, i 16)) rfl ?_
  refine loopNext _ (next := (i 15, ascii 0x22, i 17)) rfl ?_
  refine loopNext _ (next := (i 16, ascii 0x22, i 18)) rfl ?_
  refine loopNext _ (next := (i 17, ascii 0x22, i 19)) rfl ?_
  refine loopNext _ (next := (i 18, ascii 0x22, i 20)) rfl ?_
  exact loopDone _ rfl

private theorem truncateQuotes : truncateLoop tops truncModeOps quotes 18 .center true
    (i 1) (i 1) (i 82) (i 16) (i 0) (i 0) false = some (.ok (i 2, i 81)) := by
  unfold truncateLoop
  refine loopNext _ (next := (i 2, i 82, i 17, i 1, i 0, false)) rfl ?_
  exact loopDone _ rfl

private theorem bounds : stringTruncateBoundaries tops truncModeOps quotes 18 maxMarker
    ⟨.center⟩ = some (.ok (some (i 1, i 82))) := by
  unfold stringTruncateBoundaries
  rw [ite_eq_right (by decide), checkQuotes]
  have hfirst : tops.firstindex quotes = .ok (i 1) := rfl
  have hlast : tops.lastindex quotes = .ok (i 82) := startIndex
  have hwidth : tops.textwidthReplacement maxMarker = some (.ok (i 16)) := rfl
  have hzero : JuliaLean.base.strings.basic.int 0 = i 0 := by rfl
  simp only [hfirst, hlast, hwidth, hzero, truncateQuotes] <;> rfl

private theorem limitedRun :
    showTextPlain ops cio unusedContextOps plainStyled witnessUnicode digits liftJ stringify
      stringify concat (.plain ()) quotes (some (i 20)) start = .ok () expected := by
  have hclip : JuliaLean.base.int.sub (i 20) (JuliaLean.base.int.lit .i64 2) = i 18 := rfl
  have hnonneg : ¬ (i 18).val < 0 := by decide
  have hcheck : checkTextwidth tops quotes (i 18).val = some (.ok false) := checkQuotes
  have hu : (ops.codeunitSize (ops.codeunitType quotes) ==
      JuliaLean.base.int.lit .i64 1) = true := rfl
  have hfit : maxMarker.bytes.length < 2 ^ 62 := maxMarker.small
  have hmax : ((" ⋯ " ++ toString (8200 : Int) ++ " " ++ "bytes" ++ " ⋯ ").toUTF8.toList)
      = maxMarker.bytes := maxMarkerBytes
  have hn : (JuliaLean.base.int.sub (i 82) (i 2)).val = 80 := by
    change (JuliaLean.base.int.sub_int (i 82) (i 2)).val = 80
    rw [JuliaLean.Proofs.base.int.sub_int_val]
    decide
  have hi : JuliaLean.base.strings.basic.nextindOne ops quotes (i 1) = .ok (i 2) := rfl
  have ht : (JuliaLean.base.int.mul (JuliaLean.base.int.lit .i64 4)
      (JuliaLean.base.int.lit .i64 18)).val ≤ (80 : Int) := by decide
  have outBytes : (" ⋯ " ++ toString (80 : Int) ++ " " ++ "bytes" ++ " ⋯ ").toUTF8.toList =
      marker := markerBytes
  simp only [showTextPlain, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, hclip,
    ite_eq_right hnonneg, hcheck, ofString, Bool.false_eq_true, ite_false, hu, ite_true,
    maxMarkerInput, hmax, dite_eq_left hfit]
  have hb : stringTruncateBoundaries tops truncModeOps quotes (i 18).val
      ⟨maxMarker.bytes, hfit⟩ ⟨.center⟩ = some (.ok (some (i 1, i 82))) := by
    have hm : (⟨maxMarker.bytes, hfit⟩ : JString) = maxMarker := stringExt rfl
    rw [hm]
    exact bounds
  simp only [hb, ofString, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, hi, hn,
    show (" ⋯ " ++ toString (80 : Int) ++ " " ++ "bytes" ++ " ⋯ ").utf8ByteSize = 18 from
      markerSize, ite_eq_left ht, ite_true, startIndex, plainStyled, List.forIn_cons,
    printStr, show.lit, outBytes] <;> rfl

private theorem fullBytes :
    (match printQuoted ops cio witnessUnicode digits (.plain ()) quotes start with
      | .ok _ r => r.bytes.length
      | .error _ _ => 0) = 166 := by
  rfl

theorem LimitedShow_refuted : ¬ LimitedShow := by
  intro h
  have hfull : printQuoted ops cio witnessUnicode digits (.plain ()) quotes start ≠ .ok () expected := by
    intro hr
    have hb := fullBytes
    rw [hr] at hb
    exact (by decide : expected.bytes.length ≠ 166) hb
  have hw := (h ops ds unusedContextOps witnessUnicode liftJ stringify stringify concat
    quotes (i 20) start expected (by decide) limitedRun).2 hfull
  obtain ⟨head, tail, last, l, r, hlast, hleft, hright, maxReplacement, afterhead,
    hmax, hbounds, hafter, _, hwidth⟩ := hw
  have hm : maxReplacement = maxMarker := stringExt (hmax.trans (by
    have hu : (ops.codeunitSize (ops.codeunitType quotes) ==
        JuliaLean.base.int.lit .i64 1) = true := rfl
    simpa only [hu, ite_true, maxMarkerInput, skipText, show.lit] using maxMarkerBytes))
  subst maxReplacement
  change stringTruncateBoundaries tops truncModeOps quotes 18 maxMarker ⟨.center⟩ =
    some (.ok (some (head, tail))) at hbounds
  rw [bounds] at hbounds
  cases hbounds
  have hlast' : ops.lastindex quotes = .ok (i 82) := rfl
  rw [hlast'] at hlast
  cases hlast
  have hafter' : JuliaLean.base.strings.basic.nextindOne ops quotes (i 1) = .ok (i 2) := rfl
  rw [hafter'] at hafter
  cases hafter
  have hl : printQuotedView ops cio witnessUnicode digits (.plain ()) quotes (i 1) (i 1)
      start = .ok () (⟨endpoint, 0⟩ : Rec) := rfl
  change printQuotedView ops cio witnessUnicode digits (.plain ()) quotes (i 1) (i 1)
    start = _ at hleft
  rw [hl] at hleft
  cases hleft
  have hr : printQuotedView ops cio witnessUnicode digits (.plain ()) quotes (i 82) (i 82)
      start = .ok () (⟨endpoint, 0⟩ : Rec) := rfl
  change printQuotedView ops cio witnessUnicode digits (.plain ()) quotes (i 82) (i 82)
    start = _ at hright
  rw [hr] at hright
  cases hright
  have hm : (" ⋯ " ++ toString ((i 82).val - (i 2).val) ++ " " ++ "bytes" ++ " ⋯ ").toUTF8.toList =
      marker := by
    have hn : (i 82).val - (i 2).val = (80 : Int) := rfl
    rw [hn]
    exact markerBytes
  change displayCols witnessUnicode (endpoint ++ _ ++ endpoint) ≤ 20 at hwidth
  have hu : (ops.codeunitSize (ops.codeunitType quotes) ==
      JuliaLean.base.int.lit .i64 1) = true := rfl
  simp only [hu, ite_true] at hwidth
  rw [hm] at hwidth
  change displayCols witnessUnicode expected.bytes ≤ 20 at hwidth
  rw [quoteWidth] at hwidth
  omega

end LimitedWitness

end JuliaLean.Proofs.base.strings.io.OpenBatch

namespace JuliaLean.Proofs.base.strings.io
open JuliaLean JuliaLean.base JuliaLean.base.show JuliaLean.base.strings.io
open JuliaLean.Reasonable

private def openBatchContext : AnyOps Unit Unit where
  ofBool _ := ()
  asBool _ := none
  ofType _ := ()
  asType _ := none
  asDims _ := none
  egal _ _ := true

private def openBatchRuntime : JuliaLean.base.strings.search.StringRuntime where
  toCsize n := .ok n.val.toNat
  allocateString _ := .error (.jl (.methodError "allocateString"))
  preserve _ _ f := f ()
  unsafeCopyTo _ _ _ s := s

private def openBatchUnicode : JuliaLean.base.strings.unicode.Utf8proc where
  toupper := id
  tolower := id
  totitle := id
  category _ := 0
  categoryString _ := ""
  categoryAbbrev _ := ""
  islower _ := 0
  isupper _ := 0
  charwidth _ := 1
  graphemeBreak _ _ := true
  graphemeBreakStateful state _ _ := (true, state)

private abbrev openBatchDims : JInt64 × JInt64 :=
  (JuliaLean.base.iobuffer.i 0, JuliaLean.base.iobuffer.i 0)

private def reasonableBytesInput (bytes : List UInt8) : Prop :=
  ReasonableInt bytes.length ∧ ∀ byte ∈ bytes, ReasonableInt byte.toNat

private def reasonableStrArg {E V : Type} : StrArg E V → Prop
  | .float64 x => ReasonableF64 x
  | .float32 x => ReasonableFl x
  | .string s => reasonableBytesInput s.bytes
  | .substring s => reasonableBytesInput s.string.bytes ∧
      ReasonableJInt s.offset ∧ ReasonableJInt s.ncodeunits
  | .char _ => True
  | .uint64 x => ReasonableJInt x
  | .uint32 x => ReasonableJInt x
  | .int64 x => ReasonableJInt x
  | .int32 x => ReasonableJInt x
  | .other _ => True

private def reasonableSprintContext {E V : Type} : SprintContext E V → Prop
  | .none => True
  | .pair key _ => ReasonableInt key.utf8ByteSize
  | .tuple pairs => ReasonableInt pairs.length ∧
      ∀ p ∈ pairs, ReasonableInt p.1.utf8ByteSize
  | .io _ _ => True

private def reasonableStringInput {S R CU CT E : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E) (s : S) : Prop :=
  ReasonableInt (ops.iterationBound s) ∧
  ReasonableJInt (ops.ncodeunits s) ∧
  ReasonableJInt (ops.codeunitSize (ops.codeunitType s)) ∧
  ReasonableJInt (JuliaLean.base.strings.basic.sizeofString ops s) ∧
  ∀ index, ops.lastindex s = .ok index → ReasonableJInt index

private def aboveUnicode : JString := ⟨[0xf4, 0x90, 0x80, 0x80], by decide⟩

private def aboveUnicodeEscaped : JString :=
  ⟨[0x5c, 0x55, 0x31, 0x31, 0x30, 0x30, 0x30, 0x30], by decide⟩

private def packedSingletonChar : JChar := 0x00808080

private def packedSingletonSource : JString := ⟨[0x00, 0x80, 0x80, 0x80], by decide⟩

private def packedSingletonOps :=
  { JuliaLean.base.strings.search.stringBasic openBatchRuntime with
    iterateFirst := fun _ => .ok (some (packedSingletonChar, JuliaLean.base.iobuffer.i 1))
    iterateAt := fun _ _ => .ok none
    iterationBound := fun _ => 1
    lastindex := fun _ => .ok (JuliaLean.base.iobuffer.i 1) }

private theorem byteInputReasonable (b : UInt8) : ReasonableInt b.toNat := by
  have hb := b.toNat_lt
  change b.toNat ≤ 2 ^ 31
  omega

private theorem reasonableBytesFromLength (bytes : List UInt8)
    (h : ReasonableInt bytes.length) : reasonableBytesInput bytes :=
  ⟨h, fun byte _ => byteInputReasonable byte⟩

private theorem openBatchStringExt {s t : JString} (h : s.bytes = t.bytes) : s = t := by
  cases s
  cases t
  cases h
  rfl

private theorem openBatchLitUpper : show.lit "\\U" = [0x5c, 0x55] := by
  simp only [show.lit, String.toUTF8_eq_toByteArray,
    JuliaLean.Derived.Topic8.Group8.g8IoByteList] <;> rfl

private theorem openBatchLitByte : show.lit "\\x" = [0x5c, 0x78] := by
  simp only [show.lit, String.toUTF8_eq_toByteArray,
    JuliaLean.Derived.Topic8.Group8.g8IoByteList] <;> rfl

private theorem openBatchSprintEscapes
    (printer : JIO Unit Unit → BufferShowM (StrIOError JuliaLean.base.strings.search.NativeError) Unit)
    (pre : String) (digits prefixBytes : List UInt8)
    (hbody : printer (.plain ()) =
      (do
        printEscapePrefixed (bufferCharIO (V := Unit) openBatchDims) (.plain ()) pre digits
        pure ()))
    (hprefix : show.lit pre = prefixBytes)
    (initial middle after final : iobuffer.BufferState) (n m : JInt64)
    (hnew : newBufferState (iobuffer.bitsConversions .i64) (some (iobuffer.i 1)) = .ok initial)
    (hfirst : iobuffer.unsafeWrite prefixBytes initial = .ok n middle)
    (hsecond : iobuffer.unsafeWrite digits middle = .ok m after)
    (htake : iobuffer.takestring after = .ok (prefixBytes ++ digits) final) :
    sprintIOBuffer (iobuffer.bitsConversions .i64) openBatchDims openBatchContext .none
      (iobuffer.i 1) (fun io (_ : Unit) => printer io) () =
      .ok ⟨prefixBytes ++ digits⟩ := by
  apply OpenBatch.stagedSprintNone _ _ _ _ _ () initial after final () _ hnew _ htake
  change printer (.plain ()) initial = _
  rw [hbody]
  simp only [printEscapePrefixed, printValues, lockedAll, lockIO, unlockIO, tryFinally,
    MonadFinally.tryFinally', Functor.map, EStateM.map, List.forIn_cons, List.forIn_nil,
    bufferCharIO, bufferPrims, writeBufferBytes, printStr, printBytes, show.write,
    hprefix, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, liftBuffer, hfirst, hsecond] <;> rfl

private theorem aboveUnicodeEscapeBody (io : JIO Unit Unit) :
    escapeStringIO (E := JuliaLean.base.strings.search.NativeError)
      (JuliaLean.base.strings.search.stringBasic openBatchRuntime)
      (bufferCharIO openBatchDims) openBatchUnicode
      JuliaLean.Proofs.base.intfuncs.exactDigitCallees io aboveUnicode
      [ascii 0x22] [] false false =
    (do
      printEscapePrefixed (bufferCharIO openBatchDims) io "\\U"
        [0x31, 0x31, 0x30, 0x30, 0x30, 0x30]
      pure () : BufferShowM (StrIOError JuliaLean.base.strings.search.NativeError) Unit) := by
  rfl

private theorem aboveUnicodeEscapeBytes :
    (escapeDefault openBatchRuntime openBatchDims openBatchContext openBatchUnicode
      aboveUnicode).toOption.map JuliaString.bytes = some aboveUnicodeEscaped.bytes := by
  have hint : (JuliaLean.base.strings.search.stringBasic openBatchRuntime).lastindex aboveUnicode =
      .ok (JuliaLean.base.iobuffer.i 1) := by
    have value : ((JuliaLean.base.strings.search.stringBasic openBatchRuntime).lastindex
        aboveUnicode).toOption = some (JuliaLean.base.iobuffer.i 1) := by decide +kernel
    cases h : (JuliaLean.base.strings.search.stringBasic openBatchRuntime).lastindex aboveUnicode with
    | error e => rw [h] at value; cases value
    | ok i => rw [h] at value; exact congrArg Except.ok (Option.some.inj value)
  have printed := openBatchSprintEscapes (fun io =>
    escapeStringIO (E := JuliaLean.base.strings.search.NativeError)
      (JuliaLean.base.strings.search.stringBasic openBatchRuntime)
      (bufferCharIO openBatchDims) openBatchUnicode
      JuliaLean.Proofs.base.intfuncs.exactDigitCallees io aboveUnicode [ascii 0x22] [] false false)
    "\\U" [0x31, 0x31, 0x30, 0x30, 0x30, 0x30] _
    (aboveUnicodeEscapeBody (.plain ())) openBatchLitUpper _ _ _ _ _ _ rfl rfl rfl rfl
  simp only [escapeDefault, escapeString, hint, Except.mapError, Bind.bind, Except.bind,
    printed] <;> rfl

private theorem aboveUnicodeUnescapeFails :
    (unescapeDefault openBatchRuntime openBatchDims openBatchContext
      aboveUnicodeEscaped).isOk = false := by
  rfl

private theorem packedSingletonYields :
    IterYields packedSingletonOps packedSingletonSource [packedSingletonChar] := by
  refine ⟨by decide, ?_⟩
  exact ⟨JuliaLean.base.iobuffer.i 1, rfl, rfl⟩

private theorem packedSingletonInputReasonable :
    reasonableStringInput packedSingletonOps packedSingletonSource := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro index hindex
  have he : JuliaLean.base.iobuffer.i 1 = index := Except.ok.inj hindex
  cases he
  decide

private theorem packedSingletonEscapeBody (io : JIO Unit Unit) :
    escapeStringIO (E := JuliaLean.base.strings.search.NativeError)
      packedSingletonOps (bufferCharIO openBatchDims) openBatchUnicode
      JuliaLean.Proofs.base.intfuncs.exactDigitCallees io packedSingletonSource
      [] [] true true =
    (do
      printEscapePrefixed (bufferCharIO openBatchDims) io "\\x" [0x30, 0x30]
      pure () : BufferShowM (StrIOError JuliaLean.base.strings.search.NativeError) Unit) := by
  rfl

private theorem packedSingletonEscapes :
    escapeOf packedSingletonOps openBatchDims openBatchContext openBatchUnicode
      packedSingletonSource [] [] true true = .ok ⟨[0x5c, 0x78, 0x30, 0x30]⟩ := by
  have hint : packedSingletonOps.lastindex packedSingletonSource =
      .ok (JuliaLean.base.iobuffer.i 1) := rfl
  have printed := openBatchSprintEscapes (fun io =>
    escapeStringIO (E := JuliaLean.base.strings.search.NativeError)
      packedSingletonOps (bufferCharIO openBatchDims) openBatchUnicode
      JuliaLean.Proofs.base.intfuncs.exactDigitCallees io packedSingletonSource [] [] true true)
    "\\x" [0x30, 0x30] _
    (packedSingletonEscapeBody (.plain ())) openBatchLitByte _ _ _ _ _ _ rfl rfl rfl rfl
  simp only [escapeOf, escapeString, hint, Except.mapError, Bind.bind, Except.bind, printed] <;> rfl


end JuliaLean.Proofs.base.strings.io

namespace JuliaLean.Proofs.base.strings.io
open JuliaLean JuliaLean.base JuliaLean.base.show JuliaLean.base.strings.io
open JuliaLean.Reasonable

def SprintCaptureReasonable : Prop :=
  (∀ {E V Ty : Type} (ds : JInt64 × JInt64) (a : AnyOps V Ty) (bytes : List UInt8)
      (hint : JInt64),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 →
    reasonableBytesInput bytes → ReasonableJInt hint → 0 ≤ hint.val →
    ∃ out, sprintIOBuffer (JuliaLean.base.iobuffer.bitsConversions .i64) ds a .none hint
        (fun io (_ : Unit) => bufferBytes (E := E) ds bytes io) () = .ok out ∧ out.bytes = bytes) ∧
  (∀ {E V Ty R : Type} (ds : JInt64 × JInt64) (a : AnyOps V Ty) (e : E) (hint : JInt64),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 → ReasonableJInt hint →
    0 ≤ hint.val →
    sprintIOBuffer (JuliaLean.base.iobuffer.bitsConversions .i64) ds a .none hint
        (fun (_ : JIO Unit V) (_ : Unit) => (throwCallback e : BufferShowM E R)) () =
      .error (.callback e)) ∧
  (∀ {E V Ty X : Type} (ds : JInt64 × JInt64) (a : AnyOps V Ty) (showBytes : X → List UInt8)
      (x : X),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 →
    ∃ out, reprIOBuffer (E := E) ds a .none (fun io x => bufferBytes ds (showBytes x) io) x =
      .ok out ∧ out.bytes = showBytes x) ∧
  (∀ {E V Ty X : Type} (ds : JInt64 × JInt64) (a : AnyOps V Ty) (showBytes : X → List UInt8)
      (x : X),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 →
    a.asBool (a.ofBool true) = some true →
    ∃ out, limitrepr (E := E) ds a
        (fun io x => match getIO (bufferPrims (E := E) ds) io "limit" false with
          | .inl v => if a.asBool v = some true then bufferBytes ds (showBytes x) io else pure ()
          | .inr _ => pure ()) x = .ok out ∧ out.bytes = showBytes x)

theorem SprintCaptureReasonable_weaken : SprintCapture → SprintCaptureReasonable := by
  intro h
  apply And.intro
  · intro E V Ty ds a bytes hint _ _ _ _ hnonneg
    apply h.1 ds a bytes hint hnonneg
  · apply And.intro
    · intro E V Ty R ds a e hint _ _ _ hnonneg
      apply h.2.1 ds a e hint hnonneg
    · apply And.intro
      · intro E V Ty X ds a showBytes x _ _
        apply h.2.2.1 ds a showBytes x
      · intro E V Ty X ds a showBytes x _ _ hbool
        apply h.2.2.2 ds a showBytes x hbool

def StringBuildingReasonable : Prop :=
  ∀ {E V Ty : Type} (c : JuliaLean.base.intfuncs.DigitCallees) (ds : JInt64 × JInt64)
    (a : AnyOps V Ty) (xs : List (StrArg E V)) (env : SprintContext E V) (symbol : JuliaSymbol),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 → ReasonableInt xs.length →
    (∀ x ∈ xs, reasonableStrArg x) → reasonableSprintContext env →
    reasonableBytesInput symbol.name →
    (∀ x ∈ xs, PrintsBytes ds x) →
    (∀ out, printToString c ds a xs = .ok out →
      ∃ outs, xs.mapM (fun x => printToString c ds a [x]) = .ok outs ∧
        out.bytes = (outs.map (·.bytes)).flatten) ∧
    stringWithEnv c ds a env ([] : List (StrArg E V)) = .ok ⟨[]⟩ ∧
    stringSymbol symbol = ⟨symbol.name⟩ ∧
    (∀ (e : E), printToString c ds a [StrArg.other (fun _ => throwCallback e)] =
      .error (.callback e)) ∧
    stringWithEnv c ds a .none xs = printToString c ds a xs

theorem StringBuildingReasonable_weaken : StringBuilding → StringBuildingReasonable := by
  intro h E V Ty c ds a xs env symbol _ _ _ _ _ _ hprints
  apply h c ds a xs env symbol hprints

def JoinSpecReasonable : Prop :=
  (∀ {E V I X D St : Type} (ds : JInt64 × JInt64) (it : IterOps I X St) (itr : I)
      (items : List X) (showX : X → List UInt8) (showD : D → List UInt8) (delim last : D),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 → ReasonableInt items.length →
    IterOpsYields it itr items →
    let printX := fun (io : JIO Unit V) (x : X) =>
      liftShow (E := E) (bufferBytes ds (showX x) io)
    let printD := fun (io : JIO Unit V) (d : D) =>
      liftShow (E := E) (bufferBytes ds (showD d) io)
    (∃ out, joinString ds it printX printD itr (none, none) = some (.ok out) ∧
      out.bytes = joinBytes [] (items.map showX)) ∧
    (∃ out, joinString ds it printX printD itr (some delim, none) = some (.ok out) ∧
      out.bytes = joinBytes (showD delim) (items.map showX)) ∧
    (∃ out, joinString ds it printX printD itr (some delim, some last) = some (.ok out) ∧
      out.bytes = joinBytesLast (showD delim) (showD last) (items.map showX))) ∧
  (∀ {E V I X D St : Type} (ds : JInt64 × JInt64) (it : IterOps I X St) (itr : I)
      (items : List X) (showX : X → List UInt8) (showD : D → List UInt8) (delim last : D)
      (initial : JuliaLean.base.iobuffer.BufferState),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 → ReasonableInt items.length →
    IterOpsYields it itr items →
    newBufferState (JuliaLean.base.iobuffer.bitsConversions .i64)
      (some (JuliaLean.base.iobuffer.i 0)) = .ok initial →
    let p := liftPrims (E := E) (bufferPrims (V := V) ds)
    let printX := fun (io : JIO Unit V) (x : X) => printBytes p io (showX x)
    let printD := fun (io : JIO Unit V) (d : D) => printBytes p io (showD d)
    (∃ final rest, join3 it printX printD (.plain ()) itr delim initial = some (.ok ((), final)) ∧
      JuliaLean.base.iobuffer.takestring final =
        .ok (joinBytes (showD delim) (items.map showX)) rest) ∧
    (∃ final rest, join4 p it printX printD (.plain ()) itr delim last initial =
        some (.ok ((), final)) ∧
      JuliaLean.base.iobuffer.takestring final =
        .ok (joinBytesLast (showD delim) (showD last) (items.map showX)) rest))

theorem JoinSpecReasonable_weaken : JoinSpec → JoinSpecReasonable := by
  intro h
  apply And.intro
  · intro E V I X D St ds it itr items showX showD delim last _ _ _ hi
    apply h.1 ds it itr items showX showD delim last hi
  · intro E V I X D St ds it itr items showX showD delim last initial _ _ _ hi hn
    apply h.2 ds it itr items showX showD delim last initial hi hn

def EscapeRoundTripInRangeReasonable : Prop :=
  ∀ {V Ty : Type} (rt : JuliaLean.base.strings.search.StringRuntime) (ds : JInt64 × JInt64)
    (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc) (s : JString),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 → reasonableBytesInput s.bytes →
    (∀ c ∈ stringChars s, ¬ wellFormed c ∨ ∃ u, codepointOf c = some u ∧ u ≤ 0x10ffff) →
    RoundTrips rt ds a P s

theorem EscapeRoundTripInRangeReasonable_weaken :
    EscapeRoundTripInRange → EscapeRoundTripInRangeReasonable := by
  intro h V Ty rt ds a P s _ _ _ hrange
  apply h rt ds a P s hrange

def EscapeRoundTripValidReasonable : Prop :=
  ∀ {V Ty : Type} (rt : JuliaLean.base.strings.search.StringRuntime) (ds : JInt64 × JInt64)
    (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc) (s : JString),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 → reasonableBytesInput s.bytes →
    (∀ c ∈ stringChars s, wellFormed c ∧ ∃ u, codepointOf c = some u ∧ u ≤ 0x10ffff) →
    RoundTrips rt ds a P s

theorem EscapeRoundTripValidReasonable_weaken :
    EscapeRoundTripValid → EscapeRoundTripValidReasonable := by
  intro h V Ty rt ds a P s _ _ _ hrange
  apply h rt ds a P s hrange

def EscapeRoundTripAllReasonable : Prop :=
  ∀ {V Ty : Type} (rt : JuliaLean.base.strings.search.StringRuntime) (ds : JInt64 × JInt64)
    (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc) (s : JString),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 → reasonableBytesInput s.bytes →
    RoundTrips rt ds a P s

theorem EscapeRoundTripAllReasonable_weaken :
    EscapeRoundTripAll → EscapeRoundTripAllReasonable := by
  intro h V Ty rt ds a P s _ _ _
  apply h rt ds a P s

def EscapeAsciiOutputReasonable : Prop :=
  ∀ {S R CU CT E V Ty : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
      (ds : JInt64 × JInt64) (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc)
      (s : S) (esc keep : List JChar) (fullhex : Bool) (out : JuliaString),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 →
    ReasonableInt esc.length → ReasonableInt keep.length → reasonableStringInput ops s →
    (∀ c ∈ esc ++ keep, JuliaLean.base.strings.basic.isasciiChar c = true) →
    escapeOf ops ds a P s esc keep true fullhex = .ok out → ∀ b ∈ out.bytes, b.toNat < 0x80

theorem EscapeAsciiOutputReasonable_weaken :
    EscapeAsciiOutput → EscapeAsciiOutputReasonable := by
  intro h S R CU CT E V Ty ops ds a P s esc keep fullhex out _ _ _ _ _ hsets hrun
  apply h ops ds a P s esc keep fullhex out hsets hrun

def EscapeOptionsReasonable : Prop :=
  EscapeAsciiOutputReasonable ∧
  (∀ {S R CU CT E V Ty : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
      (ds : JInt64 × JInt64) (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc)
      (s : S) (c : JChar) (asciiOnly fullhex : Bool) (h : JuliaLean.base.strings.basic.Index),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 → ReasonableJInt h →
    reasonableStringInput ops s →
    IterYields ops s [c] → ops.lastindex s = .ok h → 0 ≤ h.val →
    Escapes ops ds a P s [] [c] asciiOnly fullhex (charUtf8Bytes c) ∧
    Escapes ops ds a P s [c] [] asciiOnly fullhex (0x5c :: charUtf8Bytes c)) ∧
  (∀ {S R CU CT E V Ty : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
      (ds : JInt64 × JInt64) (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc)
      (s : S) (c : JChar) (u : Nat) (asciiOnly : Bool) (h : JuliaLean.base.strings.basic.Index),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 → ReasonableInt u → ReasonableJInt h →
    reasonableStringInput ops s →
    IterYields ops s [c] → ops.lastindex s = .ok h → 0 ≤ h.val →
    JuliaLean.base.strings.basic.isasciiChar c = false → wellFormed c → codepointOf c = some u →
    (asciiOnly = true ∨ ¬ isPrint P c) →
    (u ≤ 0xffff → Escapes ops ds a P s [] [] asciiOnly true ([0x5c, 0x75] ++ hexPad u 4)) ∧
    (0xffff < u → Escapes ops ds a P s [] [] asciiOnly true ([0x5c, 0x55] ++ hexPad u 8))) ∧
  (∀ {S R CU CT E V Ty : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
      (ds : JInt64 × JInt64) (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc)
      (s : S) (c next : JChar) (u : Nat) (h : JuliaLean.base.strings.basic.Index) (out : JuliaString),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 → ReasonableInt u → ReasonableJInt h →
    reasonableStringInput ops s →
    IterYields ops s [c, next] → ops.lastindex s = .ok h → 0 ≤ h.val →
    JuliaLean.base.strings.basic.isasciiChar c = false → wellFormed c → codepointOf c = some u →
    0x80 ≤ u →
    escapeOf ops ds a P s [] [] true false = .ok out →
    let full := needFullHex (some next)
    (u ≤ 0xffff → ∃ rest, out.bytes = [0x5c, 0x75] ++ hexPad u (if full then 4 else 2) ++ rest) ∧
    (0xffff < u → ∃ rest, out.bytes = [0x5c, 0x55] ++ hexPad u (if full then 8 else 4) ++ rest)) ∧
  (∀ {S R CU CT E V Ty : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
      (ds : JInt64 × JInt64) (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc)
      (s : S) (c : JChar) (h : JuliaLean.base.strings.basic.Index),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 → ReasonableJInt h →
    reasonableStringInput ops s →
    IterYields ops s [c] → ops.lastindex s = .ok h → 0 ≤ h.val →
    JuliaLean.base.strings.basic.isasciiChar c = false → wellFormed c → isPrint P c →
    Escapes ops ds a P s [] [] false false (charUtf8Bytes c)) ∧
  (∀ c : Option JChar,
    needFullHex c = c.elim false
      (JuliaLean.base.strings.unicode.isxdigit JuliaLean.base.strings.unicode.charOps) ∧
    escapeNul c = if c.elim false (fun x => ascii 0x30 ≤ x ∧ x ≤ ascii 0x37) then "\\x00" else "\\0")

theorem EscapeOptionsReasonable_weaken : EscapeOptions → EscapeOptionsReasonable := by
  intro h
  refine ⟨EscapeAsciiOutputReasonable_weaken (fun ops ds a P s esc keep fullhex out =>
    h.1 ops ds a P s esc keep fullhex out), ?_⟩
  · apply And.intro
    · intro S R CU CT E V Ty ops ds a P s c asciiOnly fullhex index _ _ _ _ hi hl hn
      apply h.2.1 ops ds a P s c asciiOnly fullhex index hi hl hn
    · apply And.intro
      · intro S R CU CT E V Ty ops ds a P s c u asciiOnly index _ _ _ _ _ hi hl hn ha hw hc hf
        apply h.2.2.1 ops ds a P s c u asciiOnly index hi hl hn ha hw hc hf
      · apply And.intro
        · intro S R CU CT E V Ty ops ds a P s c next u index out _ _ _ _ _ hi hl hn ha hw hc hu ho
          apply h.2.2.2.1 ops ds a P s c next u index out hi hl hn ha hw hc hu ho
        · apply And.intro
          · intro S R CU CT E V Ty ops ds a P s c index _ _ _ _ hi hl hn ha hw hp
            apply h.2.2.2.2.1 ops ds a P s c index hi hl hn ha hw hp
          · apply h.2.2.2.2.2

def UnescapeOptionsReasonable : Prop :=
  ∀ {S R CU CT E V Ty : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (s : S) (h : JuliaLean.base.strings.basic.Index),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 → ReasonableJInt h →
    reasonableStringInput ops s →
    ops.lastindex s = .ok h → 0 ≤ h.val →
    (∀ c : JChar, IterYields ops s [ascii 0x5c, c] →
      Unescapes ops ds a s [c] (0x5c :: charUtf8Bytes c)) ∧
    (∀ code value : Nat,
      ReasonableInt code → ReasonableInt value →
      (code, value) ∈ [(0x61, 7), (0x62, 8), (0x74, 9), (0x6e, 10), (0x76, 11), (0x66, 12),
        (0x72, 13), (0x65, 27), (0x5c, 0x5c), (0x22, 0x22)] →
      IterYields ops s [ascii 0x5c, ascii code] → Unescapes ops ds a s [] [value.toUInt8]) ∧
    (∀ d : Nat, ReasonableInt d → d < 16 →
      IterYields ops s [ascii 0x5c, ascii 0x78, hexDigitChar d] →
      Unescapes ops ds a s [] [d.toUInt8]) ∧
    (∀ d : Nat, ReasonableInt d → d < 8 →
      IterYields ops s [ascii 0x5c, ascii (0x30 + d)] →
      Unescapes ops ds a s [] [d.toUInt8]) ∧
    (∀ d : Nat, ReasonableInt d → d < 16 →
      IterYields ops s [ascii 0x5c, ascii 0x75, hexDigitChar d] →
      Unescapes ops ds a s [] (charUtf8Bytes (ascii d))) ∧
    (∀ d : Nat, ReasonableInt d → d < 16 →
      IterYields ops s [ascii 0x5c, ascii 0x55, hexDigitChar d] →
      Unescapes ops ds a s [] (charUtf8Bytes (ascii d)))

theorem UnescapeOptionsReasonable_weaken : UnescapeOptions → UnescapeOptionsReasonable := by
  intro h S R CU CT E V Ty ops ds a s index _ _ _ _ hl hn
  apply And.intro
  · apply (h ops ds a s index hl hn).1
  · apply And.intro
    · intro code value _ _ hm hi
      apply (h ops ds a s index hl hn).2.1 code value hm hi
    · apply And.intro
      · intro d _ hd hi
        apply (h ops ds a s index hl hn).2.2.1 d hd hi
      · apply And.intro
        · intro d _ hd hi
          apply (h ops ds a s index hl hn).2.2.2.1 d hd hi
        · apply And.intro
          · intro d _ hd hi
            apply (h ops ds a s index hl hn).2.2.2.2.1 d hd hi
          · intro d _ hd hi
            apply (h ops ds a s index hl hn).2.2.2.2.2 d hd hi

def RawStringSpecReasonable : Prop :=
  ∀ {S R CU CT E V Ty : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (s : S) (cs : List JChar) (delim : JChar) (r : Rec),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 → ReasonableInt cs.length →
    reasonableBytesInput r.bytes → ReasonableInt r.depth → reasonableStringInput ops s →
    IterYields ops s cs →
    let expected := rawEscapeChars delim 0 cs
    let added := expected.length - cs.length
    escapeRawStringIO ops (recCharIO (E := E) (V := V) ds) (.plain ()) s delim r =
      .ok (JInt.wrap .i64 added) { r with bytes := r.bytes ++ charBytes expected } ∧
    (added = 0 → escapeRawString ops ds a s delim = .ok (RawStringResult.original s)) ∧
    (0 < added → 0 ≤ (JuliaLean.base.strings.basic.sizeofString ops s).val →
      escapeRawString ops ds a s delim = .ok (RawStringResult.copied (charBytes expected))) ∧
    rawStr s = s

theorem RawStringSpecReasonable_weaken : RawStringSpec → RawStringSpecReasonable := by
  intro h S R CU CT E V Ty ops ds a s cs delim r _ _ _ _ _ _ hi
  apply h ops ds a s cs delim r hi

def StringIOViewsReasonable : Prop :=
  (∀ s : JuliaString, reasonableBytesInput s.bytes → s.bytes.length < 2 ^ 62 →
    ∃ st, ioBufferString s = .ok st ∧ st.data = s.bytes ∧ st.readable = true ∧
      st.writable = false ∧ st.ptr.val = 1 ∧ st.size.val = s.bytes.length) ∧
  (∀ sub : JuliaSubString,
    reasonableBytesInput sub.string.bytes → ReasonableInt sub.offset → ReasonableInt sub.byteCount →
    sub.offset + sub.byteCount ≤ sub.string.bytes.length →
    sub.string.bytes.length < 2 ^ 62 →
    ∃ st, ioBufferSubString sub = .ok st ∧
      st.data = (sub.string.bytes.drop sub.offset).take sub.byteCount ∧ st.readable = true ∧
      st.writable = false ∧ st.ptr.val = 1 ∧ st.size.val = sub.byteCount)

theorem StringIOViewsReasonable_weaken : StringIOViews → StringIOViewsReasonable := by
  intro h
  apply And.intro
  · intro s _ hlen
    apply h.1 s hlen
  · intro sub _ _ _ hspan hlen
    apply h.2 sub hspan hlen

theorem EscapeRoundTripAllReasonable_refuted : ¬ EscapeRoundTripAllReasonable := by
  intro h
  obtain ⟨out, t, hescape, hbytes, back, hunescape, _⟩ :=
    h openBatchRuntime openBatchDims openBatchContext openBatchUnicode aboveUnicode
      (by decide) (by decide) (reasonableBytesFromLength _ (by decide))
  have he := aboveUnicodeEscapeBytes
  rw [hescape] at he
  have hout : out.bytes = aboveUnicodeEscaped.bytes := by
    exact Option.some.inj (show some out.bytes = some aboveUnicodeEscaped.bytes from he)
  have ht : t = aboveUnicodeEscaped := openBatchStringExt (hbytes.trans hout)
  cases ht
  have hf := aboveUnicodeUnescapeFails
  rw [hunescape] at hf
  cases hf

theorem EscapeRoundTripAll_refuted : ¬ EscapeRoundTripAll := by
  intro h
  exact EscapeRoundTripAllReasonable_refuted (EscapeRoundTripAllReasonable_weaken h)

theorem EscapeOptionsReasonable_refuted : ¬ EscapeOptionsReasonable := by
  intro h
  have hp := h.2.2.1 packedSingletonOps openBatchDims openBatchContext openBatchUnicode
    packedSingletonSource packedSingletonChar 0 true (JuliaLean.base.iobuffer.i 1)
    (by decide) (by decide) (by decide) (by decide)
    packedSingletonInputReasonable packedSingletonYields rfl (by decide) (by decide)
    (by unfold wellFormed; decide) rfl (Or.inl rfl)
  obtain ⟨out, hrun, hout⟩ := hp.1 (by decide)
  rw [packedSingletonEscapes] at hrun
  have heq : (⟨[0x5c, 0x78, 0x30, 0x30]⟩ : JuliaString) = out := Except.ok.inj hrun
  cases heq
  have hne : ([0x5c, 0x78, 0x30, 0x30] : List UInt8) ≠ [0x5c, 0x75] ++ hexPad 0 4 := by
    decide
  exact hne hout

theorem EscapeOptions_refuted : ¬ EscapeOptions := by
  intro h
  exact EscapeOptionsReasonable_refuted (EscapeOptionsReasonable_weaken h)

end JuliaLean.Proofs.base.strings.io

namespace JuliaLean.Proofs.base.strings.io

open JuliaLean JuliaLean.base JuliaLean.base.show JuliaLean.base.strings.io
open JuliaLean.Reasonable JuliaLean.Proofs.base.int

private theorem characterConvertNative (value : iobuffer.I) :
    int.convert .i64 value = .ok value := by
  unfold int.convert JInt.convert
  rw [dite_eq_left value.property]

private theorem wrappedIntValue (x : Int) (fit : -9223372036854775808 ≤ x ∧
    x ≤ 9223372036854775807) : (iobuffer.i x).val = x :=
  wrapInt_of_inRange .i64 _ fit

private theorem wrappedLengthValue (n : Nat) (small : n < 2 ^ 62) :
    (iobuffer.i n).val = n :=
  wrappedIntValue n (by omega)

private theorem wrappedLengthFits (n : Nat) (small : n < 2 ^ 62) :
    int.lt iobuffer.imaxval (iobuffer.i n) = false := by
  rw [lt_eq, wrappedLengthValue n small]
  apply decide_eq_false
  change ¬ (9223372036854775807 : Int) < n
  omega

private theorem wrappedAdd (a b : Int) :
    int.add (iobuffer.i a) (iobuffer.i b) = iobuffer.i (a + b) := by
  apply Subtype.ext
  rw [int.add, add_int_val]
  change wrapInt .i64 (wrapInt .i64 a + wrapInt .i64 b) = wrapInt .i64 (a + b)
  rw [wrapInt_add_left, wrapInt_add_right]

private def wrappedBuffer (bytes : List UInt8) : iobuffer.BufferState :=
  iobuffer.newBuf bytes false true false true false iobuffer.imaxval

private theorem wrappedOpenFlags :
    iobuffer.openFlags none none none none none = ⟨true, false, false, false, false⟩ := rfl

private theorem wrappedLiftNative {m : Type → Type} [Monad m]
    [MonadExceptOf iobuffer.IOErr m] (x : iobuffer.I) :
    (iobuffer.liftNative (int.convert .i64 x) : m iobuffer.I) = pure x := by
  rw [characterConvertNative]
  rfl

private theorem wrappedNew {m : Type → Type} [Monad m] [LawfulMonad m]
    {R : Type} (a : iobuffer.Access m R (List UInt8)) (bytes : List UInt8) :
    iobuffer.source_new_generic_iobuffer a (fun v => pure (iobuffer.i v.length))
        pure bytes true false true false iobuffer.imaxval =
      a.new (iobuffer.bufferFields (wrappedBuffer bytes)) := by
  simp only [iobuffer.source_new_generic_iobuffer, pure_bind]
  rfl

private theorem wrappedVectorBody {m : Type → Type} [Monad m] [LawfulMonad m]
    [MonadExceptOf iobuffer.IOErr m] {R : Type}
    (a : iobuffer.Access m R (List UInt8)) (bytes : List UInt8) (small : bytes.length < 2 ^ 62) :
    iobuffer.source_GenericIOBuffer_Vector a pure pure (fun _ => pure (iobuffer.i 1))
        (fun v => pure (iobuffer.i v.length)) (fun v => pure (iobuffer.i v.length))
        pure bytes true false true false iobuffer.imaxval false =
      (do
        let ref ← a.new (iobuffer.bufferFields (wrappedBuffer bytes))
        let current ← a.get ref
        a.set ref { current with offset := iobuffer.i 0 }
        let current ← a.get ref
        a.set ref { current with ptr := iobuffer.i 1 }
        let current ← a.get ref
        a.set ref { current with size := iobuffer.i bytes.length }
        pure ref) := by
  have zeroOffset : int.sub (iobuffer.i 1) iobuffer.one = iobuffer.i 0 := by
    apply Subtype.ext
    rw [int.sub, sub_int_val]
    change wrapInt .i64 ((1 : Int) - 1) = (iobuffer.i 0).val
    exact congrArg (wrapInt .i64) (Int.sub_self 1)
  have ptr : int.add (iobuffer.i 0) iobuffer.one = iobuffer.i 1 := by
    change int.add (iobuffer.i 0) (iobuffer.i 1) = _
    rw [wrappedAdd, Int.zero_add]
  have size : int.add (iobuffer.i bytes.length) (iobuffer.i 0) =
      iobuffer.i bytes.length := by rw [wrappedAdd, Int.add_zero]
  have convert : (fun n : iobuffer.I => iobuffer.liftNative (m := m) (int.convert .i64 n)) =
      pure := funext wrappedLiftNative
  simp only [iobuffer.source_GenericIOBuffer_Vector, pure_bind, wrappedLengthFits _ small,
    Bool.not_false, Bool.false_eq_true, if_false, if_true, convert, wrappedNew,
    zeroOffset, ptr, size]

private theorem wrappedStringRun (s : JuliaString) (small : s.bytes.length < 2 ^ 62) :
    ioBufferString s = .ok (wrappedBuffer s.bytes) := by
  have convert : (fun n : iobuffer.I => iobuffer.liftNative (m := ViewM) (int.convert .i64 n)) =
      pure := funext wrappedLiftNative
  simp only [ioBufferString, ioBufferOfString, iobuffer.iobufferDataVector,
    iobuffer.source_IOBuffer_data, wrappedOpenFlags, iobuffer.bitsConversions, pure_bind, convert]
  rw [wrappedVectorBody _ s.bytes small]
  rfl

private theorem wrappedAbstractVectorBody {m : Type → Type} [Monad m] [LawfulMonad m]
    [MonadExceptOf iobuffer.IOErr m] [MonadExceptOf abstractarray.ArrayError m] {R : Type}
    (a : iobuffer.Access m R (List UInt8)) (bytes : List UInt8) (small : bytes.length < 2 ^ 62) :
    iobuffer.source_GenericIOBuffer a (fun _ => pure (iobuffer.i 1)) pure
        (fun v => pure (iobuffer.i v.length)) pure pure bytes true false true false
        iobuffer.imaxval false = a.new (iobuffer.bufferFields (wrappedBuffer bytes)) := by
  have noOffset : ((iobuffer.i 1).val != (1 : Int)) = false := rfl
  simp only [iobuffer.source_GenericIOBuffer, iobuffer.source_GenericIOBuffer_typed,
    abstractarray.requireOneBased, abstractarray.hasOffsetVector, pure_bind, noOffset,
    Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false, if_true, if_false,
    wrappedLengthFits _ small, wrappedNew, bind_pure]

private theorem wrappedSubstringStop (first last : iobuffer.I) (offset count : Nat)
    (firstValue : first.val = (offset : Int) + 1)
    (lastValue : last.val = (offset : Int) + count) :
    (JuliaLean.Proofs.base.range.unitStop first last).val = (offset : Int) + count := by
  rw [JuliaLean.Proofs.base.range.unitStop_val, firstValue, lastValue]
  split <;> omega

private theorem wrappedByteWindow (bytes : List UInt8) (offset count : Nat)
    (first stop : iobuffer.I)
    (firstValue : first.val = (offset : Int) + 1)
    (stopValue : stop.val = (offset : Int) + count)
    (within : offset + count ≤ bytes.length) :
    viewBytes bytes ⟨first, stop⟩ = (pure ((bytes.drop offset).take count) : SubViewM _) := by
  unfold viewBytes
  change (if stop.val < first.val then pure [] else
    if first.val < 1 ∨ stop.val > bytes.length then
      throwThe abstractarray.ArrayError (.julia .boundsError)
    else pure ((bytes.drop (first.val - 1).toNat).take
      (stop.val - first.val + 1).toNat)) = _
  rw [firstValue, stopValue]
  by_cases nonempty : 0 < count
  · rw [if_neg (by omega), if_neg (by omega)]
    have start : ((offset : Int) + 1 - 1).toNat = offset := by omega
    have length : ((offset : Int) + count - ((offset : Int) + 1) + 1).toNat = count := by omega
    rw [start, length]
  · have empty : count = 0 := by omega
    rw [if_pos (by omega), empty, List.take_zero]

private theorem wrappedSubstringBounds (offset count size : Nat)
    (within : offset + count ≤ size) (small : size < 2 ^ 62) :
    (-9223372036854775808 ≤ (offset : Int) + 1 ∧
      (offset : Int) + 1 ≤ 9223372036854775807) ∧
    (-9223372036854775808 ≤ (offset : Int) + count ∧
      (offset : Int) + count ≤ 9223372036854775807) := by omega

private theorem wrappedViewOfIndices (bytes : List UInt8) (offset count : Nat)
    (first last : iobuffer.I) (firstValue : first.val = (offset : Int) + 1)
    (lastValue : last.val = (offset : Int) + count)
    (within : offset + count ≤ bytes.length) :
    ∃ indices, range.colon_T_T_Real first last = .ok indices ∧
      viewBytes bytes indices = (pure ((bytes.drop offset).take count) : SubViewM _) := by
  let stop := JuliaLean.Proofs.base.range.unitStop first last
  exact ⟨⟨first, stop⟩, JuliaLean.Proofs.base.range.colon_unit first last,
    wrappedByteWindow bytes offset count first stop firstValue
      (wrappedSubstringStop first last offset count firstValue lastValue) within⟩

private theorem wrappedSubstringView (s : JuliaSubString)
    (within : s.offset + s.byteCount ≤ s.string.bytes.length)
    (small : s.string.bytes.length < 2 ^ 62) :
    ∃ indices, range.colon_T_T_Real (iobuffer.i ((s.offset : Int) + 1))
        (iobuffer.i ((s.offset : Int) + s.byteCount)) = .ok indices ∧
      viewBytes s.string.bytes indices =
        (pure ((s.string.bytes.drop s.offset).take s.byteCount) : SubViewM _) := by
  obtain ⟨firstBound, lastBound⟩ := wrappedSubstringBounds _ _ _ within small
  exact wrappedViewOfIndices s.string.bytes s.offset s.byteCount _ _
    (wrappedIntValue _ firstBound) (wrappedIntValue _ lastBound) within

private theorem wrappedSubstringAction (s : JuliaSubString)
    (within : s.offset + s.byteCount ≤ s.string.bytes.length)
    (small : s.string.bytes.length < 2 ^ 62) :
    (ioBufferOfSubString subViewAccess (fun str => pure str.bytes) viewBytes
      (fun _ => pure (iobuffer.i 1)) pure
      (fun v => pure (iobuffer.i v.length)) pure s : SubViewM Unit) =
    subViewAccess.new (iobuffer.bufferFields
      (wrappedBuffer ((s.string.bytes.drop s.offset).take s.byteCount))) := by
  obtain ⟨r, indices, view⟩ := wrappedSubstringView s within small
  let bytes := (s.string.bytes.drop s.offset).take s.byteCount
  have byteLength : bytes.length ≤ s.byteCount := by
    rw [show bytes.length = min s.byteCount (s.string.bytes.drop s.offset).length from
      List.length_take]
    exact Nat.min_le_left _ _
  have convert : (fun n : iobuffer.I => iobuffer.liftNative (m := SubViewM) (int.convert .i64 n)) =
      pure := funext wrappedLiftNative
  simp only [ioBufferOfSubString, wrappedAdd, indices, view,
    iobuffer.iobufferData, iobuffer.source_IOBuffer_data, wrappedOpenFlags,
    iobuffer.bitsConversions, pure_bind, convert]
  exact wrappedAbstractVectorBody _ bytes (by omega)

private theorem wrappedSubstringRun (s : JuliaSubString)
    (within : s.offset + s.byteCount ≤ s.string.bytes.length)
    (small : s.string.bytes.length < 2 ^ 62) :
    ioBufferSubString s = .ok (wrappedBuffer ((s.string.bytes.drop s.offset).take s.byteCount)) := by
  unfold ioBufferSubString
  rw [wrappedSubstringAction s within small]
  rfl

theorem StringIOViews_proven : StringIOViews := by
  constructor
  · intro s small
    exact ⟨wrappedBuffer s.bytes, wrappedStringRun s small, rfl, rfl, rfl, rfl,
      wrappedLengthValue _ small⟩
  · intro s within small
    let bytes := (s.string.bytes.drop s.offset).take s.byteCount
    have byteLength : bytes.length = s.byteCount := by
      simp only [bytes, List.length_take, List.length_drop]
      omega
    refine ⟨wrappedBuffer bytes, wrappedSubstringRun s within small, rfl, rfl, rfl, rfl, ?_⟩
    change (iobuffer.i bytes.length).val = s.byteCount
    rw [wrappedLengthValue _ (by omega), byteLength]

theorem StringIOViewsReasonable_proven : StringIOViewsReasonable :=
  StringIOViewsReasonable_weaken StringIOViews_proven

private theorem characterConvertUnsigned (value : iobuffer.I) (hzero : 0 ≤ value.val) :
    int.convert .u64 value = .ok (iobuffer.u value.val) := by
  have hnative := value.property
  have hfit : IntTy.u64.min ≤ value.val ∧ value.val ≤ IntTy.u64.max := by
    change 0 ≤ value.val ∧ value.val ≤ 18446744073709551615
    change -9223372036854775808 ≤ value.val ∧ value.val ≤ 9223372036854775807 at hnative
    omega
  unfold int.convert JInt.convert
  rw [dite_eq_left hfit]
  apply congrArg Except.ok
  apply Subtype.ext
  exact (wrapInt_of_inRange .u64 value.val hfit).symm

private theorem characterNativeMin (x y : iobuffer.I) : int.jmin x y = iobuffer.imin x y := by
  apply Subtype.ext
  rw [jmin_val]
  unfold iobuffer.imin
  split <;> omega

private theorem characterNativeMax (x y : iobuffer.I) : int.jmax x y = iobuffer.imax x y := by
  apply Subtype.ext
  rw [jmax_val]
  unfold iobuffer.imax
  split <;> omega

private theorem characterInitialBufferNative (hint : JInt64)
    (hzero : 0 ≤ hint.val) :
    newBufferState (iobuffer.bitsConversions .i64) (some hint) =
      .ok (appendState (List.replicate hint.val.toNat 0) 0) := by
  have hnative := hint.property
  change -9223372036854775808 ≤ hint.val ∧ hint.val ≤ 9223372036854775807 at hnative
  have hmax : int.jmax iobuffer.zero hint = hint := by
    rw [characterNativeMax]
    unfold iobuffer.imax
    rw [if_neg (by change ¬ hint.val < 0; omega)]
  have hmin : int.jmin iobuffer.imaxval hint = hint := by
    rw [characterNativeMin]
    unfold iobuffer.imin
    change (if hint.val < 9223372036854775807 then hint else iobuffer.imaxval) = hint
    split
    · rfl
    · apply Subtype.ext
      change (9223372036854775807 : Int) = hint.val
      omega
  have hu : (iobuffer.u hint.val).val = hint.val := by
    change wrapInt .u64 hint.val = hint.val
    apply wrapInt_of_inRange
    change 0 ≤ hint.val ∧ hint.val ≤ 18446744073709551615
    omega
  have hnegative : int.lt iobuffer.imaxval iobuffer.zero = false := rfl
  simp only [newBufferState, iobuffer.iobufferEmpty, iobuffer.source_IOBuffer_empty,
    iobuffer.bitsConversions, characterConvertNative, iobuffer.liftNative,
    Except.mapError, iobuffer.liftIO, Pure.pure, StateT.pure, Bind.bind,
    StateT.bind, Except.bind, Except.pure, hnegative, Bool.false_eq_true,
    if_false, hmax, hmin, iobuffer.source_StringMemory,
    JuliaLean.base.strings.string.stringN, JuliaLean.base.strings.string.unsafeWrapMemory,
    characterConvertUnsigned hint hzero, hu, iobuffer.source_new_generic_iobuffer,
    iobuffer.nativeInt, List.length_replicate, iobuffer.openFlags,
    iobuffer.ctorStateAccess, iobuffer.bufferFields, iobuffer.updateBufferFields,
    StateT.run, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set,
    StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
     appendState, iobuffer.newBuf]
  rfl

private theorem unescapeUnlocked {E V : Type} (ds : JInt64 × JInt64)
    (io : JIO Unit V) (action : BufferShowM E Unit) :
    lockedAll (bufferPrims ds) io action = action := by
  cases io <;> funext state <;>
    simp only [lockedAll, lockIO, unlockIO, bufferPrims, Bind.bind, EStateM.bind,
     lock_IOContext, unlock_IOContext, Pure.pure, EStateM.pure, tryFinally, MonadFinally.tryFinally', Functor.map, EStateM.map] <;>
    cases action state with
    | ok value _ => cases value <;> rfl
    | error _ _ => rfl

namespace OpenBatch.LimitedWitness

private theorem limitedInputReasonable : reasonableStringInput ops quotes := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro index hindex
  have he : i 82 = index := Except.ok.inj hindex
  cases he
  decide

end OpenBatch.LimitedWitness

/-! ## ASCII byte preservation through the actual buffer and escape scanner -/

private def asciiPayload (bytes : List UInt8) : Prop :=
  ∀ byte ∈ bytes, byte.toNat < 128

private theorem asciiPayloadNil : asciiPayload [] := by
  intro byte h
  cases h

private theorem asciiPayloadCons (head : UInt8) (tail : List UInt8)
    (hh : head.toNat < 128) (ht : asciiPayload tail) : asciiPayload (head :: tail) := by
  intro byte h
  simp only [List.mem_cons] at h
  rcases h with rfl | h
  · exact hh
  · exact ht byte h

private theorem asciiPayloadTail (head : UInt8) (tail : List UInt8)
    (h : asciiPayload (head :: tail)) : asciiPayload tail := by
  intro byte hb
  apply h byte
  simp only [List.mem_cons]
  exact Or.inr hb

private theorem asciiPayloadAppend (left right : List UInt8)
    (hl : asciiPayload left) (hr : asciiPayload right) : asciiPayload (left ++ right) := by
  intro byte hb
  simp only [List.mem_append] at hb
  rcases hb with hb | hb
  · exact hl byte hb
  · exact hr byte hb

private theorem asciiPayloadTake (bytes : List UInt8) (n : Nat)
    (h : asciiPayload bytes) : asciiPayload (bytes.take n) := by
  induction n generalizing bytes with
  | zero => exact asciiPayloadNil
  | succ n ih =>
    cases bytes with
    | nil => exact asciiPayloadNil
    | cons head tail =>
      change asciiPayload (head :: tail.take n)
      apply asciiPayloadCons
      · apply h head
        simp only [List.mem_cons]
        exact Or.inl trivial
      · exact ih tail (asciiPayloadTail head tail h)

private theorem asciiPayloadDrop (bytes : List UInt8) (n : Nat)
    (h : asciiPayload bytes) : asciiPayload (bytes.drop n) := by
  induction n generalizing bytes with
  | zero => exact h
  | succ n ih =>
    cases bytes with
    | nil => exact asciiPayloadNil
    | cons head tail =>
      exact ih tail (asciiPayloadTail head tail h)

private theorem asciiPayloadSet (bytes : List UInt8) (index : Nat) (value : UInt8)
    (h : asciiPayload bytes) (hv : value.toNat < 128) :
    asciiPayload (bytes.set index value) := by
  induction bytes generalizing index with
  | nil => exact asciiPayloadNil
  | cons head tail ih =>
    cases index with
    | zero => exact asciiPayloadCons value tail hv (asciiPayloadTail head tail h)
    | succ index =>
      apply asciiPayloadCons
      · apply h head
        simp only [List.mem_cons]
        exact Or.inl trivial
      · exact ih index (asciiPayloadTail head tail h)

private theorem asciiPayloadZeros (n : Nat) : asciiPayload (List.replicate n 0) := by
  induction n with
  | zero => exact asciiPayloadNil
  | succ n ih =>
    change asciiPayload ((0 : UInt8) :: List.replicate n 0)
    exact asciiPayloadCons 0 _ (by decide) ih

private theorem asciiPayloadCharLoop (fuel : Nat) (value : UInt32)
    (hvalue : value.toNat < 128) : asciiPayload (charUtf8BytesLoop fuel value) := by
  induction fuel generalizing value with
  | zero => exact asciiPayloadNil
  | succ fuel ih =>
    have hhead : ((value &&& 0xff).toUInt8).toNat < 128 := by
      rw [UInt32.toNat_toUInt8, UInt32.toNat_and]
      have hmask : value.toNat &&& (0xff : UInt32).toNat ≤ value.toNat :=
        Nat.and_le_left
      omega
    have hnext : (value >>> 8).toNat < 128 := by
      rw [UInt32.toNat_shiftRight]
      have hshift := Nat.shiftRight_le value.toNat ((8 : UInt32).toNat % 32)
      omega
    simp only [charUtf8BytesLoop]
    split
    · exact asciiPayloadCons _ [] hhead asciiPayloadNil
    · exact asciiPayloadCons _ _ hhead (ih _ hnext)

private theorem asciiPayloadPackedChar (char : JChar)
    (hchar : (JuliaLean.base.strings.basic.bswap32 char).toNat < 128) :
    asciiPayload (charUtf8Bytes char) :=
  asciiPayloadCharLoop 4 _ hchar

private theorem asciiPayloadSlice (bytes : List UInt8) (first last : Int)
    (h : asciiPayload bytes) : asciiPayload (iobuffer.slice bytes first last) :=
  asciiPayloadTake _ _ (asciiPayloadDrop _ _ h)

private theorem asciiPayloadCopyto (dest src out : List UInt8)
    (destIndex srcIndex count : iobuffer.I)
    (hd : asciiPayload dest) (hs : asciiPayload src)
    (hr : iobuffer.copyto dest destIndex src srcIndex count = .ok out) :
    asciiPayload out := by
  unfold iobuffer.copyto at hr
  split at hr
  · cases hr
    exact hd
  · split at hr
    · cases hr
    · split at hr
      · cases hr
        simpa only [List.append_assoc] using
          asciiPayloadAppend _ _
            (asciiPayloadAppend _ _ (asciiPayloadTake _ _ hd)
              (asciiPayloadSlice _ _ _ hs))
            (asciiPayloadDrop _ _ hd)
      · cases hr

private theorem asciiPayloadWriteAt (memory : Bool) (dest bytes out : List UInt8)
    (index : iobuffer.I) (hd : asciiPayload dest) (hb : asciiPayload bytes)
    (hr : iobuffer.writeAt memory dest index bytes = .ok out) : asciiPayload out := by
  unfold iobuffer.writeAt at hr
  split at hr
  · cases hr
    exact hd
  · split at hr
    · cases hr
      simpa only [List.append_assoc] using asciiPayloadAppend _ _
        (asciiPayloadAppend _ _ (asciiPayloadTake _ _ hd) hb)
        (asciiPayloadDrop _ _ hd)
    · split at hr <;> cases hr

private theorem asciiPayloadSetChecked (dest out : List UInt8) (index : iobuffer.I)
    (byte : UInt8) (hd : asciiPayload dest) (hb : byte.toNat < 128)
    (hr : iobuffer.setChecked dest index byte = .ok out) : asciiPayload out := by
  unfold iobuffer.setChecked at hr
  split at hr
  · cases hr
    exact asciiPayloadSet _ _ _ hd hb
  · cases hr

private theorem asciiPayloadAllocated (count : iobuffer.I) (out : List UInt8)
    (hr : iobuffer.stringMemory count = .ok out) : asciiPayload out := by
  unfold iobuffer.stringMemory at hr
  split at hr
  · cases hr
  · cases hr
    exact asciiPayloadZeros _

private theorem asciiPayloadSimilar (state : iobuffer.BufferState)
    (count : iobuffer.I) (out : List UInt8)
    (hr : iobuffer.similarData state count = .ok out) : asciiPayload out := by
  unfold iobuffer.similarData at hr
  split at hr
  · exact asciiPayloadAllocated _ _ hr
  · cases hr

private theorem asciiPayloadMemoryTake (state final : iobuffer.BufferState)
    (out : List UInt8) (hm : state.isMemory = true) (hs : asciiPayload state.data)
    (hr : iobuffer.takestring state = .ok out final) : asciiPayload out := by
  unfold iobuffer.takestring at hr
  simp only [Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    hm, Bool.not_true, Bool.false_eq_true, if_false] at hr
  by_cases hreinit : state.reinit = true
  · simp only [hreinit, if_true, Pure.pure, EStateM.pure] at hr
    cases hr
    exact asciiPayloadNil
  · simp only [hreinit, if_false] at hr
    by_cases hwritable : state.writable = true
    · simp only [hwritable, if_true] at hr
      cases hspan : iobuffer.getUsedSpan state with
      | error error =>
        simp only [hspan, iobuffer.lift, Bind.bind, EStateM.bind,
          throw, MonadExceptOf.throw, EStateM.throw] at hr
        cases hr
      | ok span =>
        rcases span with ⟨first, last⟩
        simp only [hspan, iobuffer.lift, Pure.pure, EStateM.pure,
          Bind.bind, EStateM.bind, set, MonadStateOf.set, EStateM.set] at hr
        cases hr
        split
        · exact asciiPayloadNil
        · exact asciiPayloadSlice _ _ _ hs
    · simp only [hwritable, if_false] at hr
      cases hspan : iobuffer.getUsedSpan state with
      | error error =>
        simp only [hspan, iobuffer.lift, Bind.bind, EStateM.bind,
          throw, MonadExceptOf.throw, EStateM.throw] at hr
        cases hr
      | ok span =>
        rcases span with ⟨first, last⟩
        simp only [hspan, iobuffer.lift, Pure.pure, EStateM.pure,
          Bind.bind, EStateM.bind] at hr
        cases hr
        exact asciiPayloadSlice _ _ _ hs

private def asciiState (state : iobuffer.BufferState) : Prop :=
  state.isMemory = true ∧ asciiPayload state.data

private def asciiM {E A : Type} (action : EStateM E iobuffer.BufferState A)
    (post : A → Prop) : Prop :=
  ∀ initial, asciiState initial → ∀ value final, action initial = .ok value final →
    asciiState final ∧ post value

private theorem asciiPure {E A : Type} (value : A) (post : A → Prop) (h : post value) :
    asciiM (pure value : EStateM E iobuffer.BufferState A) post := by
  intro initial hi result final hr
  change EStateM.Result.ok value initial = .ok result final at hr
  cases hr
  exact ⟨hi, h⟩

private theorem asciiBind {E A B : Type}
    (action : EStateM E iobuffer.BufferState A)
    (cont : A → EStateM E iobuffer.BufferState B)
    (p : A → Prop) (q : B → Prop)
    (ha : asciiM action p) (hc : ∀ value, p value → asciiM (cont value) q) :
    asciiM (action >>= cont) q := by
  intro initial hi result final hr
  simp only [Bind.bind, EStateM.bind] at hr
  cases he : action initial with
  | error error next => rw [he] at hr; cases hr
  | ok value next =>
    rw [he] at hr
    obtain ⟨hn, hv⟩ := ha initial hi value next he
    exact hc value hv next hn result final hr

private theorem asciiThrow {E A : Type} (error : E) (post : A → Prop) :
    asciiM (throw error : EStateM E iobuffer.BufferState A) post := by
  intro initial hi value final hr
  cases hr

private theorem asciiGet {E : Type} :
    asciiM (get : EStateM E iobuffer.BufferState iobuffer.BufferState) asciiState := by
  intro initial hi value final hr
  change EStateM.Result.ok initial initial = .ok value final at hr
  cases hr
  exact ⟨hi, hi⟩

private theorem asciiSet {E : Type} (next : iobuffer.BufferState) (hn : asciiState next) :
    asciiM (set next : EStateM E iobuffer.BufferState Unit) (fun _ => True) := by
  intro initial hi value final hr
  change EStateM.Result.ok () next = .ok value final at hr
  cases hr
  exact ⟨hn, trivial⟩

private theorem asciiLift {A : Type} (result : Except iobuffer.IOErr A) (post : A → Prop)
    (hp : ∀ value, result = .ok value → post value) :
    asciiM (iobuffer.lift result) post := by
  cases result with
  | ok value => exact asciiPure value post (hp value rfl)
  | error error => exact asciiThrow error post

private theorem asciiLiftAny {A : Type} (result : Except iobuffer.IOErr A) :
    asciiM (iobuffer.lift result) (fun _ => True) :=
  asciiLift result _ (fun _ _ => trivial)

private theorem asciiLiftBuffer {E A : Type} (action : iobuffer.M A) (post : A → Prop)
    (ha : asciiM action post) : asciiM (liftBuffer (E := E) action) post := by
  intro initial hi value final hr
  unfold liftBuffer at hr
  cases he : action initial with
  | error error next => rw [he] at hr; cases hr
  | ok value' next =>
    rw [he] at hr
    have hgood := ha initial hi value' next he
    cases hr
    exact hgood

private theorem asciiForIn {E A B : Type} (xs : List A) (initial : B)
    (body : A → B → EStateM E iobuffer.BufferState (ForInStep B))
    (hb : ∀ value ∈ xs, ∀ state, asciiM (body value state) (fun _ => True)) :
    asciiM (forIn xs initial body) (fun _ => True) := by
  induction xs generalizing initial with
  | nil => exact asciiPure _ _ trivial
  | cons first rest ih =>
    rw [List.forIn_cons]
    apply asciiBind _ _ _ _ (hb first List.mem_cons_self initial)
    intro step _
    cases step with
    | done result => exact asciiPure _ _ trivial
    | yield result =>
      exact ih result (fun value hv state => hb value (List.mem_cons_of_mem first hv) state)

private theorem asciiCompact : asciiM iobuffer.compact (fun _ => True) := by
  unfold iobuffer.compact
  apply asciiBind _ _ _ _ asciiGet
  intro state hs
  apply asciiBind _ _ _ _ (asciiLiftAny _)
  intro span _
  rcases span with ⟨first, last⟩
  dsimp only
  split
  · exact asciiPure _ (fun _ => True) trivial
  · apply asciiBind _ _ _ _ (asciiLift _ asciiPayload (fun data hd =>
      asciiPayloadCopyto _ _ _ _ _ _ hs.2 hs.2 hd))
    intro data hd
    let next := { state with
      data := data
      offset := -iobuffer.getCompacted state - ((first - iobuffer.i 1) - iobuffer.getOffset state)
      ptr := state.ptr - (first - iobuffer.i 1)
      size := state.size - (first - iobuffer.i 1) }
    apply asciiBind _ _ _ _ (asciiSet next ⟨hs.1, hd⟩)
    intro _ _
    exact asciiPure _ _ trivial

private theorem asciiResize (count : iobuffer.I) (exactSize : Bool) :
    asciiM (iobuffer.resize count exactSize) (fun _ => True) := by
  unfold iobuffer.resize
  apply asciiBind _ _ _ _ asciiGet
  intro state hs
  apply asciiBind _ _ _ _ (asciiLiftAny _)
  intro span _
  rcases span with ⟨first, last⟩
  generalize (if exactSize then count else iobuffer.imin state.maxsize (iobuffer.overallocation count)) = newSize
  apply asciiBind _ _ _ _ (asciiLift _ asciiPayload (fun data hd =>
    asciiPayloadSimilar _ _ _ hd))
  intro data hd
  apply asciiBind _ _ _ _ (asciiSet { state with data } ⟨hs.1, hd⟩)
  intro _ _
  dsimp only
  split
  · exact asciiPure _ (fun _ => True) trivial
  · split
    · apply asciiBind _ _ _ _ (asciiPure data asciiPayload hd)
      intro copied hc
      exact asciiSet _ ⟨hs.1, hc⟩
    · apply asciiBind _ _ _ _ (asciiLift _ asciiPayload (fun copied hc =>
        asciiPayloadCopyto _ _ _ _ _ _ hd hs.2 hc))
      intro copied hc
      exact asciiSet _ ⟨hs.1, hc⟩

private theorem asciiReallocate (count : iobuffer.U) :
    asciiM (iobuffer.ensureroomReallocate count) (fun _ => True) := by
  unfold iobuffer.ensureroomReallocate
  apply asciiBind _ _ _ _ asciiGet
  intro state hs
  split
  · exact asciiThrow _ _
  · apply asciiBind _ _ _ _ (asciiLift _ asciiPayload (fun data hd =>
      asciiPayloadSimilar _ _ _ hd))
    intro data hd
    exact asciiSet _ ⟨hs.1, hd⟩

private theorem asciiDiscard {E A : Type} (action : EStateM E iobuffer.BufferState A)
    (h : asciiM action (fun _ => True)) :
    asciiM (discard action) (fun _ => True) := by
  intro initial hi result final hr
  change EStateM.map (fun _ => PUnit.unit) action initial = .ok result final at hr
  unfold EStateM.map at hr
  cases ha : action initial with
  | error error next => rw [ha] at hr; cases hr
  | ok value next =>
    rw [ha] at hr
    cases hr
    exact h initial hi value _ ha

private theorem asciiSlowpath (count : iobuffer.U) (available : iobuffer.I) :
    asciiM (iobuffer.ensureroomSlowpath count available) (fun _ => True) := by
  unfold iobuffer.ensureroomSlowpath
  apply asciiBind _ _ _ _ asciiGet
  intro state hs
  apply asciiBind _ _ _ _ (asciiLiftAny _)
  intro span _
  rcases span with ⟨first, last⟩
  dsimp only
  split
  · apply asciiBind _ _ _ _ asciiCompact
    intro _ _
    exact asciiPure _ _ trivial
  · apply asciiBind _ _ _ _ (asciiLiftAny _)
    intro requested _
    split
    · split
      · apply asciiBind _ _ _ _ (asciiDiscard _ asciiCompact)
        intro _ _
        apply asciiBind _ _ _ _ asciiGet
        intro current hc
        split
        · exact asciiResize _ true
        · exact asciiPure _ (fun _ => True) trivial
      · apply asciiBind _ _ _ _ asciiGet
        intro current hc
        split
        · exact asciiResize _ true
        · exact asciiPure _ (fun _ => True) trivial
    · exact asciiResize _ false

private theorem asciiRoom (count : iobuffer.U) :
    asciiM (iobuffer.ensureroom count) (fun _ => True) := by
  unfold iobuffer.ensureroom
  apply asciiBind _ _ _ _ asciiGet
  intro state hs
  split
  · exact asciiReallocate count
  · dsimp only
    split <;> (try dsimp only) <;> split
    all_goals first | exact asciiSlowpath _ _ | exact asciiPure _ (fun _ => True) trivial

private theorem asciiWriteByte (byte : UInt8) (hb : byte.toNat < 128) :
    asciiM (iobuffer.writeByte byte) (fun _ => True) := by
  unfold iobuffer.writeByte
  apply asciiBind _ _ _ _ (asciiRoom _)
  intro _ _
  apply asciiBind _ _ _ _ asciiGet
  intro state hs
  split <;> dsimp only <;> split
  all_goals first
    | exact asciiPure _ (fun _ => True) trivial
    | apply asciiBind _ _ _ _ (asciiLift _ asciiPayload (fun data hd =>
        asciiPayloadSetChecked _ _ _ _ hs.2 hb hd))
      intro data hd
      apply asciiBind _ _ (fun _ => True) _ (asciiSet _ (by exact ⟨hs.1, hd⟩))
      intro _ _
      exact asciiPure _ _ trivial

private theorem asciiWriteBytes (bytes : List UInt8) (hb : asciiPayload bytes) :
    asciiM (iobuffer.unsafeWrite bytes) (fun _ => True) := by
  unfold iobuffer.unsafeWrite
  apply asciiBind _ _ _ _ (asciiRoom _)
  intro _ _
  apply asciiBind _ _ _ _ asciiGet
  intro state hs
  apply asciiBind _ _ _ _ (asciiLift _ asciiPayload (fun data hd =>
    asciiPayloadWriteAt _ _ _ _ _ hs.2 (asciiPayloadTake _ _ hb) hd))
  intro data hd
  apply asciiBind _ _ (fun _ => True) _ (asciiSet _ (by exact ⟨hs.1, hd⟩))
  intro _ _
  exact asciiPure _ _ trivial

private theorem asciiBufferBytes {E V : Type} (ds : JInt64 × JInt64)
    (bytes : List UInt8) (hb : asciiPayload bytes) :
    asciiM (printBytes (bufferPrims (E := E) (V := V) ds) (.plain ()) bytes)
      (fun _ => True) := by
  change asciiM (do let _ ← liftBuffer (iobuffer.unsafeWrite bytes); pure ()) _
  apply asciiBind _ _ _ _ (asciiLiftBuffer _ _ (asciiWriteBytes bytes hb))
  intro _ _
  exact asciiPure _ _ trivial

private theorem asciiBufferChar {E V : Type} (ds : JInt64 × JInt64) (char : JChar)
    (hc : asciiPayload (charUtf8Bytes char)) :
    asciiM (printChar (bufferCharIO (E := E) (V := V) ds) (.plain ()) char)
      (fun _ => True) := by
  unfold printChar writeChar
  apply asciiBind
  · apply asciiBind
    · apply asciiForIn
      intro byte hb count
      apply asciiBind _ _ _ _ (asciiLiftBuffer _ _ (asciiWriteByte byte (hc byte hb)))
      intro written _
      exact asciiPure _ _ trivial
    · intro count _
      exact asciiPure _ _ trivial
  · intro _ _
    exact asciiPure _ _ trivial

private theorem asciiBufferValues {E V : Type} (ds : JInt64 × JInt64)
    (actions : List (BufferShowM E Unit))
    (ha : ∀ action ∈ actions, asciiM action (fun _ => True)) :
    asciiM (printValues (bufferPrims (E := E) (V := V) ds) (.plain ()) actions)
      (fun _ => True) := by
  unfold printValues
  rw [unescapeUnlocked]
  apply asciiBind
  · apply asciiForIn
    intro action haction _
    apply asciiBind _ _ _ _ (ha action haction)
    intro _ _
    exact asciiPure _ _ trivial
  · intro _ _
    exact asciiPure _ _ trivial

private theorem asciiBufferPair {E V : Type} (ds : JInt64 × JInt64)
    (first second : BufferShowM E Unit)
    (hf : asciiM first (fun _ => True)) (hs : asciiM second (fun _ => True)) :
    asciiM (printValues (bufferPrims (E := E) (V := V) ds) (.plain ()) [first, second])
      (fun _ => True) := by
  apply asciiBufferValues
  intro action haction
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at haction
  rcases haction with rfl | rfl
  · exact hf
  · exact hs

private theorem asciiPayloadOfAll (bytes : List UInt8)
    (h : bytes.all (fun byte => decide (byte.toNat < 128)) = true) :
    asciiPayload bytes := by
  induction bytes with
  | nil => exact asciiPayloadNil
  | cons byte rest ih =>
    change (decide (byte.toNat < 128) &&
      rest.all (fun byte => decide (byte.toNat < 128))) = true at h
    have hh : decide (byte.toNat < 128) = true ∧ rest.all (fun byte => decide (byte.toNat < 128)) = true := by
      simpa only [Bool.and_eq_true] using h
    exact asciiPayloadCons byte rest (of_decide_eq_true hh.1) (ih hh.2)

private theorem asciiOfString {E A : Type} (value : Except E A) :
    asciiM (ofString value : BufferShowM (StrIOError E) A) (fun _ => True) := by
  cases value with
  | ok value => exact asciiPure _ _ trivial
  | error error => exact asciiThrow _ _

private theorem asciiOfUnicode {E A : Type}
    (value : JuliaLean.base.strings.unicode.UResult A) :
    asciiM (ofUnicode (E := E) value : BufferShowM (StrIOError E) A)
      (fun _ => True) := by
  cases value with
  | ok value => exact asciiPure _ _ trivial
  | error error => exact asciiThrow _ _

private theorem asciiLookup {A : Type} (values : List A) (p : A → Prop)
    (h : ∀ value ∈ values, p value) (index : Nat) (value : A)
    (he : values[index]? = some value) : p value := by
  exact h value (List.mem_of_getElem? he)

private theorem asciiControlTable (letter : Char) (h : letter ∈ "abtnvfr".toList) :
    asciiPayload (charUtf8Bytes (asciiLit letter.toNat.toUInt32)) := by
  have ht : "abtnvfr".toList = ['a', 'b', 't', 'n', 'v', 'f', 'r'] := by decide
  rw [ht] at h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact asciiPayloadOfAll _ (by decide)

private theorem asciiControl {E : Type} (char : JChar) :
    asciiM (controlLetter (E := E) char : BufferShowM (StrIOError E) JChar)
      (fun letter => asciiPayload (charUtf8Bytes letter)) := by
  unfold controlLetter ofChar
  apply asciiBind _ _ _ _ (asciiOfUnicode (E := E) _)
  intro codepoint _
  cases he : ("abtnvfr".toList[codepoint.toNat - 7]?) with
  | none => exact asciiThrow _ _
  | some letter =>
    exact asciiPure _ _ (asciiLookup "abtnvfr".toList _ asciiControlTable _ letter he)

private theorem asciiBackslash : asciiPayload (charUtf8Bytes (asciiLit 0x5c)) :=
  asciiPayloadOfAll _ (by decide)

private theorem asciiLiteralByte : asciiPayload (show.lit "\\x") := by
  have h : show.lit "\\x" = [0x5c, 0x78] := by
    simp only [show.lit, String.toUTF8_eq_toByteArray,
      JuliaLean.Derived.Topic8.Group8.g8IoByteList] <;> rfl
  rw [h]
  exact asciiPayloadOfAll _ (by decide)

private theorem asciiLiteralShort : asciiPayload (show.lit "\\u") := by
  have h : show.lit "\\u" = [0x5c, 0x75] := by
    simp only [show.lit, String.toUTF8_eq_toByteArray,
      JuliaLean.Derived.Topic8.Group8.g8IoByteList] <;> rfl
  rw [h]
  exact asciiPayloadOfAll _ (by decide)

private theorem asciiLiteralLong : asciiPayload (show.lit "\\U") := by
  have h : show.lit "\\U" = [0x5c, 0x55] := by
    simp only [show.lit, String.toUTF8_eq_toByteArray,
      JuliaLean.Derived.Topic8.Group8.g8IoByteList] <;> rfl
  rw [h]
  exact asciiPayloadOfAll _ (by decide)

private theorem asciiLiteralEsc : asciiPayload (show.lit "\\e") := by
  have h : show.lit "\\e" = [0x5c, 0x65] := by
    simp only [show.lit, String.toUTF8_eq_toByteArray,
      JuliaLean.Derived.Topic8.Group8.g8IoByteList] <;> rfl
  rw [h]
  exact asciiPayloadOfAll _ (by decide)

private theorem asciiLiteralSlash : asciiPayload (show.lit "\\\\") := by
  have h : show.lit "\\\\" = [0x5c, 0x5c] := by
    simp only [show.lit, String.toUTF8_eq_toByteArray,
      JuliaLean.Derived.Topic8.Group8.g8IoByteList] <;> rfl
  rw [h]
  exact asciiPayloadOfAll _ (by decide)

private theorem asciiLiteralNul : asciiPayload (show.lit "\\0") := by
  have h : show.lit "\\0" = [0x5c, 0x30] := by
    simp only [show.lit, String.toUTF8_eq_toByteArray,
      JuliaLean.Derived.Topic8.Group8.g8IoByteList] <;> rfl
  rw [h]
  exact asciiPayloadOfAll _ (by decide)

private theorem asciiLiteralNulHex : asciiPayload (show.lit "\\x00") := by
  have h : show.lit "\\x00" = [0x5c, 0x78, 0x30, 0x30] := by
    simp only [show.lit, String.toUTF8_eq_toByteArray,
      JuliaLean.Derived.Topic8.Group8.g8IoByteList] <;> rfl
  rw [h]
  exact asciiPayloadOfAll _ (by decide)

private theorem asciiEscapeNul (next : Option JChar) :
    asciiPayload (show.lit (escapeNul next)) := by
  cases next with
  | none => exact asciiLiteralNul
  | some char =>
    unfold escapeNul
    split
    · split
      · exact asciiLiteralNulHex
      · exact asciiLiteralNul
    · exact asciiLiteralNul

private theorem asciiEscapePrefixed {E V : Type} (ds : JInt64 × JInt64)
    (pre : String) (bytes : Bytes)
    (hp : asciiPayload (show.lit pre)) (hb : asciiPayload bytes) :
    asciiM (printEscapePrefixed (bufferCharIO (E := E) (V := V) ds)
      (.plain ()) pre bytes) (fun _ => True) := by
  exact asciiBufferPair ds _ _ (asciiBufferBytes ds _ hp) (asciiBufferBytes ds _ hb)

/- These private predicates separate character and numeral formatting.
   Both are discharged below for the actual model calls. -/
private def AsciiPackedBridge : Prop :=
  ∀ char, JuliaLean.base.strings.basic.isasciiChar char = true →
    asciiPayload (charUtf8Bytes char)

/- The installed classifier uses the byte-swapped packed character. -/
private theorem asciiPackedBridge : AsciiPackedBridge := by
  intro char hchar
  apply asciiPayloadPackedChar
  change decide ((JuliaLean.base.strings.basic.bswap32 char).toNat < 128) = true at hchar
  exact of_decide_eq_true hchar

private def AsciiDigitsBridge : Prop :=
  ∀ {E : Type} {type : IntTy} (number : JInt type) (pad : Nat),
    (type = .u8 ∨ type = .u32) → (pad = 2 ∨ pad = 4 ∨ pad = 8) →
    asciiM (show.stringBits JuliaLean.Proofs.base.intfuncs.exactDigitCallees number
      (JInt.wrap .i64 16) (JInt.wrap .i64 pad) : BufferShowM (StrIOError E) Bytes)
      asciiPayload

private theorem asciiHex {E : Type} (bridge : AsciiDigitsBridge)
    (char : JChar) (pad : Nat) (hp : pad = 2 ∨ pad = 4 ∨ pad = 8) :
    asciiM (hexCodepoint (E := E) JuliaLean.Proofs.base.intfuncs.exactDigitCallees char pad :
      BufferShowM (StrIOError E) Bytes) asciiPayload := by
  unfold hexCodepoint ofChar
  apply asciiBind _ _ _ _ (asciiOfUnicode (E := E) _)
  intro codepoint _
  exact bridge _ pad (Or.inr rfl) hp

private theorem asciiPopfirst {E S R CU CT : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E) (s : S)
    (state : Stateful) :
    asciiM (popfirst (stringStep (m := BufferShowM (StrIOError E)) ops s) state)
      (fun _ => True) := by
  rcases state with ⟨fuel, next⟩
  cases next with
  | none => exact asciiPure _ _ trivial
  | some pair =>
    rcases pair with ⟨char, index⟩
    cases fuel with
    | zero => exact asciiPure _ _ trivial
    | succ fuel =>
      apply asciiBind _ _ _ _ (asciiOfString _)
      intro _ _
      exact asciiPure _ _ trivial

private theorem asciiMember {A : Type} [BEq A] [LawfulBEq A]
    (values : List A) (value : A) (h : values.contains value = true) : value ∈ values := by
  exact List.contains_iff_mem.mp h

private theorem asciiEscapeLoop {S R CU CT E V : Type}
    (packed : AsciiPackedBridge) (digits : AsciiDigitsBridge)
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (P : JuliaLean.base.strings.unicode.Utf8proc) (s : S)
    (esc keep : List JChar) (fullhex : Bool)
    (hascii : ∀ char ∈ esc ++ keep,
      JuliaLean.base.strings.basic.isasciiChar char = true)
    (passes : Nat) (state : Stateful) :
    asciiM (escapeLoop (E := E) (stringStep ops s)
      (bufferCharIO (E := StrIOError E) (V := V) ds) P
      JuliaLean.Proofs.base.intfuncs.exactDigitCallees (.plain ())
      esc keep true fullhex passes state) (fun _ => True) := by
  induction passes generalizing state with
  | zero => exact asciiPure _ _ trivial
  | succ passes ih =>
    rw [escapeLoop]
    apply asciiBind _ _ _ _ (asciiPopfirst ops s state)
    intro popped _
    cases popped with
    | none => exact asciiPure _ _ trivial
    | some pair =>
      rcases pair with ⟨char, next⟩
      dsimp only
      split
      · rename_i hesc
        have hc : asciiPayload (charUtf8Bytes char) := packed char (hascii char (by
          simp only [List.mem_append]
          exact Or.inl (asciiMember esc char hesc)))
        apply asciiBind _ _ _ _ (asciiBufferPair ds _ _
          (asciiBufferChar ds _ asciiBackslash) (asciiBufferChar ds char hc))
        intro _ _
        exact ih next
      · split
        · rename_i hkeep
          have hc : asciiPayload (charUtf8Bytes char) := packed char (hascii char (by
            simp only [List.mem_append]
            exact Or.inr (asciiMember keep char hkeep)))
          apply asciiBind _ _ _ _ (asciiBufferChar ds char hc)
          intro _ _
          exact ih next
        · split
          · rename_i hchar
            have hc := packed char hchar
            split
            · apply asciiBind _ _ _ _ (asciiBufferBytes ds _ (asciiEscapeNul _))
              intro _ _
              exact ih next
            · split
              · apply asciiBind _ _ _ _ (asciiBufferBytes ds _ asciiLiteralEsc)
                intro _ _
                exact ih next
              · split
                · apply asciiBind _ _ _ _ (asciiBufferBytes ds _ asciiLiteralSlash)
                  intro _ _
                  exact ih next
                · split
                  · apply asciiBind _ _ _ _ (asciiControl (E := E) char)
                    intro letter hl
                    apply asciiBind _ _ _ _ (asciiBufferPair ds _ _
                      (asciiBufferChar ds _ asciiBackslash) (asciiBufferChar ds letter hl))
                    intro _ _
                    exact ih next
                  · apply asciiBind _ _ _ _ (asciiOfUnicode (E := E) _)
                    intro printable _
                    split
                    · apply asciiBind _ _ _ _ (asciiBufferChar ds char hc)
                      intro _ _
                      exact ih next
                    · apply asciiBind _ _ _ _ (asciiHex (E := E) digits char 2 (Or.inl rfl))
                      intro bytes hb
                      apply asciiBind _ _ _ _
                        (asciiEscapePrefixed ds "\\x" bytes asciiLiteralByte hb)
                      intro _ _
                      exact ih next
          · split
            · apply asciiBind _ _ _ _ (asciiOfUnicode (E := E) _)
              intro printable _
              simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false]
              split
              · apply asciiBind _ _ _ _ (asciiHex (E := E) digits char 2 (Or.inl rfl))
                intro bytes hb
                apply asciiBind _ _ _ _
                  (asciiEscapePrefixed ds "\\x" bytes asciiLiteralByte hb)
                intro _ _
                exact ih next
              · split
                · apply asciiBind _ _ _ _ (asciiHex (E := E) digits char _ (by
                    split
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inl rfl))
                  intro bytes hb
                  apply asciiBind _ _ _ _
                    (asciiEscapePrefixed ds "\\u" bytes asciiLiteralShort hb)
                  intro _ _
                  exact ih next
                · apply asciiBind _ _ _ _ (asciiHex (E := E) digits char _ (by
                    split
                    · exact Or.inr (Or.inr rfl)
                    · exact Or.inr (Or.inl rfl)))
                  intro bytes hb
                  apply asciiBind _ _ _ _
                    (asciiEscapePrefixed ds "\\U" bytes asciiLiteralLong hb)
                  intro _ _
                  exact ih next
            · apply asciiBind
              · apply asciiForIn
                intro byte hbyte accumulator
                apply asciiBind _ _ _ _ (digits (JInt.wrap .u8 byte.toNat) 2
                  (Or.inl rfl) (Or.inl rfl))
                intro bytes hb
                apply asciiBind _ _ _ _
                  (asciiEscapePrefixed ds "\\x" bytes asciiLiteralByte hb)
                intro _ _
                exact asciiPure _ _ trivial
              · intro _ _
                exact ih next

private theorem asciiEscapeStringIO {S R CU CT E V : Type}
    (packed : AsciiPackedBridge) (digits : AsciiDigitsBridge)
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (P : JuliaLean.base.strings.unicode.Utf8proc) (s : S)
    (esc keep : List JChar) (fullhex : Bool)
    (hascii : ∀ char ∈ esc ++ keep,
      JuliaLean.base.strings.basic.isasciiChar char = true) :
    asciiM (escapeStringIO ops (bufferCharIO (E := StrIOError E) (V := V) ds)
      P JuliaLean.Proofs.base.intfuncs.exactDigitCallees (.plain ())
      s esc keep true fullhex) (fun _ => True) := by
  unfold escapeStringIO statefulOf
  apply asciiBind (p := fun _ => True)
  · apply asciiBind _ _ _ _ (asciiOfString _)
    intro _ _
    exact asciiPure _ _ trivial
  · intro state _
    exact asciiEscapeLoop packed digits ops ds P s esc keep fullhex hascii _ state

private theorem asciiInitialBufferNegative (hint : JInt64) (hnegative : hint.val < 0) :
    newBufferState (iobuffer.bitsConversions .i64) (some hint) =
      .ok (appendState [] 0) := by
  have hmax : int.jmax iobuffer.zero hint = iobuffer.zero := by
    rw [characterNativeMax]
    unfold iobuffer.imax
    rw [if_pos (by change hint.val < 0; exact hnegative)]
  have hmin : int.jmin iobuffer.imaxval iobuffer.zero = iobuffer.zero := rfl
  have hunsigned := characterConvertUnsigned iobuffer.zero (by decide)
  have hu : (iobuffer.u iobuffer.zero.val).val = iobuffer.zero.val := rfl
  have hsize : int.lt iobuffer.imaxval iobuffer.zero = false := rfl
  simp only [newBufferState, iobuffer.iobufferEmpty, iobuffer.source_IOBuffer_empty,
    iobuffer.bitsConversions, characterConvertNative, iobuffer.liftNative,
    Except.mapError, iobuffer.liftIO, Pure.pure, StateT.pure, Bind.bind,
    StateT.bind, Except.bind, Except.pure, hsize, Bool.false_eq_true,
    if_false, hmax, hmin, iobuffer.source_StringMemory,
    JuliaLean.base.strings.string.stringN, JuliaLean.base.strings.string.unsafeWrapMemory,
    hunsigned, hu, iobuffer.source_new_generic_iobuffer,
    iobuffer.nativeInt, List.length_replicate, iobuffer.openFlags,
    iobuffer.ctorStateAccess, iobuffer.bufferFields, iobuffer.updateBufferFields,
    StateT.run, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set,
    StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    appendState, iobuffer.newBuf]
  all_goals rfl

private theorem asciiInitialBuffer (hint : JInt64) :
    ∃ initial, newBufferState (iobuffer.bitsConversions .i64) (some hint) = .ok initial ∧
      asciiState initial := by
  by_cases hzero : 0 ≤ hint.val
  · refine ⟨appendState (List.replicate hint.val.toNat 0) 0,
      characterInitialBufferNative hint hzero, ?_⟩
    exact ⟨rfl, asciiPayloadZeros _⟩
  · refine ⟨appendState [] 0, asciiInitialBufferNegative hint (by omega), ?_⟩
    exact ⟨rfl, asciiPayloadNil⟩

private theorem asciiSprint {E V Ty : Type} (ds : JInt64 × JInt64)
    (context : AnyOps V Ty) (hint : JInt64)
    (body : JIO Unit V → Unit → BufferShowM E Unit)
    (hb : asciiM (body (.plain ()) ()) (fun _ => True)) (out : JuliaString)
    (hr : sprintIOBuffer (iobuffer.bitsConversions .i64) ds context .none hint body () =
      .ok out) : asciiPayload out.bytes := by
  obtain ⟨initial, hnew, hi⟩ := asciiInitialBuffer hint
  simp only [sprintIOBuffer, hnew, Except.mapError, Bind.bind, Except.bind,
    sprintContext, Pure.pure, EStateM.pure, EStateM.bind] at hr
  cases hbody : body (.plain ()) () initial with
  | error error next =>
    rw [hbody] at hr
    cases hr
  | ok value next =>
    rw [hbody] at hr
    have hn := (hb initial hi value next hbody).1
    cases htake : iobuffer.takestring next with
    | error error final =>
      simp only [liftBuffer, htake] at hr
      cases hr
    | ok bytes final =>
      simp only [liftBuffer, htake, Except.pure] at hr
      cases hr
      exact asciiPayloadMemoryTake next final bytes hn.1 hn.2 htake

private theorem asciiEscapeConditional (packed : AsciiPackedBridge)
    (digits : AsciiDigitsBridge) : EscapeAsciiOutput := by
  intro S R CU CT E V Ty ops ds context P s esc keep fullhex out hascii hescape
  unfold escapeOf escapeString at hescape
  cases hh : ops.lastindex s with
  | error error =>
    simp only [hh, Except.mapError, Bind.bind, Except.bind] at hescape
    cases hescape
  | ok hint =>
    simp only [hh, Except.mapError, Bind.bind, Except.bind] at hescape
    exact asciiSprint ds context hint _
      (asciiEscapeStringIO packed digits ops ds P s esc keep fullhex hascii) out hescape

private theorem asciiEscapeFromDigits (digits : AsciiDigitsBridge) : EscapeAsciiOutput :=
  asciiEscapeConditional asciiPackedBridge digits

private def asciiDigitSafe (buffer : JuliaLean.base.intfuncs.Buffer) : Prop :=
  ∀ byte ∈ buffer.bytes, byte < 128

private theorem asciiDigitSet (bytes : List Nat) (index value : Nat)
    (hsafe : ∀ byte ∈ bytes, byte < 128) (hvalue : value < 128) :
    ∀ byte ∈ bytes.set index value, byte < 128 := by
  induction bytes generalizing index with
  | nil => intro byte h; cases h
  | cons head tail ih =>
    have hhead : head < 128 := hsafe head (by simp)
    have htail : ∀ byte ∈ tail, byte < 128 := by
      intro byte hb
      exact hsafe byte (by simp [hb])
    cases index with
    | zero =>
      intro byte hb
      simp only [List.set, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hvalue
      · exact htail byte hb
    | succ index =>
      intro byte hb
      simp only [List.set, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hhead
      · exact ih index htail byte hb

private theorem asciiDigitZeroList (count : Nat) :
    ∀ byte ∈ List.replicate count (0 : Nat), byte < 128 := by
  induction count with
  | zero => intro byte h; cases h
  | succ count ih =>
    intro byte hb
    simp only [List.replicate_succ, List.mem_cons] at hb
    rcases hb with rfl | hb
    · decide
    · exact ih byte hb

private theorem asciiDigitStoreSafe (buffer : JuliaLean.base.intfuncs.Buffer) (index : Int) (value : Nat)
    (hsafe : asciiDigitSafe buffer) (hvalue : value < 128) :
    asciiDigitSafe (JuliaLean.base.intfuncs.store buffer index value) := by
  apply asciiDigitSet buffer.bytes (index - 1).toNat (value % 256) hsafe
  rw [Nat.mod_eq_of_lt (by omega : value < 256)]
  exact hvalue

private theorem asciiDigitMinusSignSafe (negative : Bool) (buffer : JuliaLean.base.intfuncs.Buffer)
    (hsafe : asciiDigitSafe buffer) : asciiDigitSafe (JuliaLean.base.intfuncs.minusSign negative buffer) := by
  cases negative with
  | false => exact hsafe
  | true => exact asciiDigitStoreSafe buffer 1 45 hsafe (by decide)

private theorem asciiDigitHexCharBound (digit : Nat) (hdigit : digit < 16) :
    JuliaLean.base.intfuncs.hexChar digit < 128 := by
  unfold JuliaLean.base.intfuncs.hexChar
  split <;> omega

private theorem asciiDigitHexLoopSafe {U : Type} (lowByte : U → Nat) (shr : U → Nat → U)
    (fuel : Nat) (buffer : JuliaLean.base.intfuncs.Buffer) (value : U) (index : Int)
    (hsafe : asciiDigitSafe buffer) :
    asciiDigitSafe (JuliaLean.base.intfuncs.hexLoop lowByte shr fuel buffer value index).1 := by
  induction fuel generalizing buffer value index with
  | zero => exact hsafe
  | succ fuel ih =>
    simp only [JuliaLean.base.intfuncs.hexLoop]
    split
    · exact hsafe
    · have hbyte : lowByte value % 256 < 256 := Nat.mod_lt _ (by decide)
      have hhigh : JuliaLean.base.intfuncs.hexChar ((lowByte value % 256) / 16) < 128 :=
        asciiDigitHexCharBound _ (by omega)
      have hlow : JuliaLean.base.intfuncs.hexChar ((lowByte value % 256) % 16) < 128 :=
        asciiDigitHexCharBound _ (Nat.mod_lt _ (by decide))
      exact ih _ _ _
        (asciiDigitStoreSafe _ _ _ (asciiDigitStoreSafe _ _ _ hsafe hhigh) hlow)

private theorem asciiDigitNewBufferSafe (count : Int) (buffer : JuliaLean.base.intfuncs.Buffer)
    (h : JuliaLean.base.intfuncs.newBuffer count = .ok buffer) : asciiDigitSafe buffer := by
  unfold JuliaLean.base.intfuncs.newBuffer at h
  cases hc : JInt.convert (IntTy.u64.name) .u64 count with
  | error error =>
    simp only [hc, Bind.bind, Except.bind] at h
    cases h
  | ok length =>
    simp only [hc, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases h
    exact asciiDigitZeroList length.val.toNat

private theorem asciiDigitHexAscii {U : Type} (topBit : U → Nat) (lowByte : U → Nat)
    (shr : U → Nat → U) (value : U) (pad : JInt64) (negative : Bool)
    (buffer : JuliaLean.base.intfuncs.Buffer) (h : JuliaLean.base.intfuncs.hex topBit lowByte shr value pad negative = .ok buffer) :
    ∀ byte ∈ buffer.bytes, byte < 128 := by
  let width : Int := (topBit value + 3) / 4
  let count := wrapInt .i64 (JuliaLean.base.intfuncs.boolInt negative + max pad.val width)
  change (do
    let initial ← JuliaLean.base.intfuncs.newBuffer count
    let (stored, remaining, index) :=
      JuliaLean.base.intfuncs.hexLoop lowByte shr (count.toNat / 2 + 1) initial value count
    let stored := if index > JuliaLean.base.intfuncs.boolInt negative then
        JuliaLean.base.intfuncs.store stored index (JuliaLean.base.intfuncs.hexChar (lowByte remaining % 16)) else stored
    pure (JuliaLean.base.intfuncs.minusSign negative stored)) = .ok buffer at h
  cases hnew : JuliaLean.base.intfuncs.newBuffer count with
  | error error =>
    simp only [hnew, Bind.bind, Except.bind] at h
    cases h
  | ok initial =>
    simp only [hnew, Bind.bind, Except.bind] at h
    have hinitial := asciiDigitNewBufferSafe count initial hnew
    have hsafe := asciiDigitHexLoopSafe lowByte shr (count.toNat / 2 + 1)
      initial value count hinitial
    generalize hloop : JuliaLean.base.intfuncs.hexLoop lowByte shr (count.toNat / 2 + 1)
      initial value count = result at h hsafe
    rcases result with ⟨stored, remaining, index⟩
    have hlast : asciiDigitSafe (if index > JuliaLean.base.intfuncs.boolInt negative then
        JuliaLean.base.intfuncs.store stored index (JuliaLean.base.intfuncs.hexChar (lowByte remaining % 16)) else stored) := by
      split
      · exact asciiDigitStoreSafe _ _ _ hsafe
          (asciiDigitHexCharBound _ (Nat.mod_lt _ (by decide)))
      · exact hsafe
    have hfinish := asciiDigitMinusSignSafe negative _ hlast
    exact (Except.ok.inj h) ▸ hfinish

private theorem asciiNatBytes (values : List Nat)
    (hvalues : ∀ value ∈ values, value < 128) :
    asciiPayload (values.map UInt8.ofNat) := by
  intro byte hbyte
  obtain ⟨value, hvalue, rfl⟩ := List.mem_map.mp hbyte
  have hv := hvalues value hvalue
  change (UInt8.ofNat value).toNat < 128
  rw [UInt8.toNat_ofNat']
  omega

private theorem asciiOfJlPost {E A : Type} (value : Jl A) (post : A → Prop)
    (h : ∀ output, value = .ok output → post output) :
    asciiM (ofJl value : BufferShowM (StrIOError E) A) post := by
  cases value with
  | ok output => exact asciiPure _ _ (h output rfl)
  | error error => exact asciiThrow _ _

private theorem asciiStringBitsHex {type : IntTy} (number : JInt type) (pad : JInt64)
    (out : JuliaLean.base.intfuncs.Buffer)
    (h : JuliaLean.base.intfuncs.stringBits JuliaLean.Proofs.base.intfuncs.exactDigitCallees
      number (JInt.wrap .i64 16) pad = .ok out) :
    ∀ byte ∈ out.bytes, byte < 128 := by
  simp only [JuliaLean.base.intfuncs.stringBits, JuliaLean.base.intfuncs.string_Integer,
    show (JInt.wrap .i64 16).val = 16 from rfl,
    show (16 : Int) ≠ 2 by decide, show (16 : Int) ≠ 8 by decide,
    show (16 : Int) ≠ 10 by decide, if_false, if_true] at h
  unfold JuliaLean.base.intfuncs.formatHex at h
  exact asciiDigitHexAscii _ _ _ _ _ _ out h

private theorem asciiShowBitsHex {E : Type} {type : IntTy}
    (number : JInt type) (pad : JInt64) :
    asciiM (show.stringBits JuliaLean.Proofs.base.intfuncs.exactDigitCallees
      number (JInt.wrap .i64 16) pad : BufferShowM (StrIOError E) Bytes) asciiPayload := by
  unfold show.stringBits
  apply asciiBind _ _ _ _ (asciiOfJlPost _
    (fun buffer : JuliaLean.base.intfuncs.Buffer => ∀ byte ∈ buffer.bytes, byte < 128)
    (asciiStringBitsHex number pad))
  intro buffer hb
  exact asciiPure _ _ (asciiNatBytes buffer.bytes hb)

private theorem asciiDigitsBridge : AsciiDigitsBridge := by
  intro E type number pad _ _
  exact asciiShowBitsHex number (JInt.wrap .i64 pad)

/-! ## New reasonable tiers and negative certificates -/

def SizeHintSpecReasonable : Prop :=
  (∀ {E V Ty Args R : Type} (ds : JInt64 × JInt64) (a : AnyOps V Ty)
      (f : JIO Unit V → Args → BufferShowM E R) (args : Args) (h₁ h₂ : JInt64),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 →
    ReasonableJInt h₁ → ReasonableJInt h₂ →
    0 ≤ h₁.val → 0 ≤ h₂.val →
    sprintIOBuffer (JuliaLean.base.iobuffer.bitsConversions .i64) ds a .none h₁ f args =
      sprintIOBuffer (JuliaLean.base.iobuffer.bitsConversions .i64) ds a .none h₂ f args) ∧
  (∀ {E V Ty : Type} (c : JuliaLean.base.intfuncs.DigitCallees) (ds : JInt64 × JInt64)
      (a : AnyOps V Ty) (xs : List (StrArg E V)) (hints : List JInt64),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 →
    ReasonableInt xs.length → (∀ x ∈ xs, reasonableStrArg x) →
    ReasonableInt hints.length → (∀ hint ∈ hints, ReasonableJInt hint) →
    xs ≠ [] →
    Forall2 (fun x h => strSizehint c x = .ok h) xs hints →
    0 ≤ (hints.foldl JuliaLean.base.int.add (JuliaLean.base.int.lit .i64 0)).val →
    printToString c ds a xs =
      bufferRun ds a (fun io (_ : Unit) => do for x in xs do printArg c ds a io x))

theorem SizeHintSpecReasonable_weaken : SizeHintSpec → SizeHintSpecReasonable := by
  intro h
  apply And.intro
  · intro E V Ty Args R ds a f args h₁ h₂ _ _ _ _ hp hq
    apply h.1 ds a f args h₁ h₂ hp hq
  · intro E V Ty c ds a xs hints _ _ _ _ _ _ hxs hh hn
    apply h.2 c ds a xs hints hxs hh hn

def LimitedShowReasonable : Prop :=
  ∀ {S R CU CT E V Ty : Type} (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (P : JuliaLean.base.strings.unicode.Utf8proc)
    (liftJ : JlError → E) (stringify : S → Except E S) (stringifyRepl : JString → Except E S)
    (concat : List (JuliaLean.base.strings.util.TruncPiece S (List JChar)) → Except E S)
    (s : S) (limit : JInt64) (r r' : Rec),
    ReasonableJInt ds.1 → ReasonableJInt ds.2 → ReasonableJInt limit →
    reasonableBytesInput r.bytes → ReasonableInt r.depth → reasonableStringInput ops s →
    let cio := recCharIO (E := E) (V := V) ds
    let digits := JuliaLean.Proofs.base.intfuncs.exactDigitCallees
    let clipped := if limit.val - 2 < 0 then 0 else limit.val - 2
    let tops := truncOps ops P liftJ stringify stringifyRepl concat
    let shown := printQuoted ops cio P digits (.plain ()) s
    2 ≤ limit.val →
    showTextPlain ops cio a plainStyled P digits liftJ stringify stringifyRepl concat (.plain ()) s
      (some limit) r = .ok () r' →
    (JuliaLean.base.strings.util.checkTextwidth tops s clipped = some (.ok true) →
      shown r = .ok () r') ∧
    (shown r ≠ .ok () r' →
      ∃ (head tail last : JuliaLean.base.strings.basic.Index) (h t : Rec),
        ops.lastindex s = .ok last ∧
        printQuotedView ops cio P digits (.plain ()) s (JuliaLean.base.int.lit .i64 1) head
          { r with bytes := [] } = .ok () h ∧
        printQuotedView ops cio P digits (.plain ()) s tail last { h with bytes := [] } = .ok () t ∧
        let units := if ops.codeunitSize (ops.codeunitType s) == JuliaLean.base.int.lit .i64 1 then
          "bytes" else "code units"
        let skipText := fun (skip : Int) => " ⋯ " ++ toString skip ++ " " ++ units ++ " ⋯ "
        ∃ (maxReplacement : JString) (afterhead : JuliaLean.base.strings.basic.Index),
          maxReplacement.bytes = (skipText (JuliaLean.base.int.mul (ops.ncodeunits s)
            (JuliaLean.base.int.lit .i64 100)).val).toUTF8.toList ∧
          JuliaLean.base.strings.util.stringTruncateBoundaries tops
            JuliaLean.base.strings.util.truncModeOps s clipped maxReplacement
            ⟨JuliaLean.base.strings.util.TruncMode.center⟩ = some (.ok (some (head, tail))) ∧
          JuliaLean.base.strings.basic.nextindOne ops s head = .ok afterhead ∧
          let marker := (skipText (tail.val - afterhead.val)).toUTF8.toList
          r'.bytes = r.bytes ++ h.bytes ++ marker ++ t.bytes ∧
          displayCols P (h.bytes ++ marker ++ t.bytes) ≤ limit.val)

theorem LimitedShowReasonable_weaken : LimitedShow → LimitedShowReasonable := by
  intro h S R CU CT E V Ty ops ds a P liftJ stringify stringifyRepl concat s limit r r' _ _ _ _ _ _
  apply h ops ds a P liftJ stringify stringifyRepl concat s limit r r'

namespace OpenBatch

theorem SizeHintSpecReasonable_refuted : ¬ SizeHintSpecReasonable := by
  intro h
  have bad := h.1
    (JuliaLean.base.iobuffer.i 0, JuliaLean.base.iobuffer.i 0)
    unusedContextOps capacityPrinter ()
    (JuliaLean.base.iobuffer.i 0) (JuliaLean.base.iobuffer.i 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [zeroHintOutput, oneHintOutput] at bad
  cases bad

namespace LimitedWitness

open JuliaLean.base.strings.util

theorem LimitedShowReasonable_refuted : ¬ LimitedShowReasonable := by
  intro h
  have hfull : printQuoted ops cio witnessUnicode digits (.plain ()) quotes start ≠ .ok () expected := by
    intro hr
    have hb := fullBytes
    rw [hr] at hb
    exact (by decide : expected.bytes.length ≠ 166) hb
  have hw := (h ops ds unusedContextOps witnessUnicode liftJ stringify stringify concat
    quotes (i 20) start expected
      (by decide) (by decide) (by decide)
      (reasonableBytesFromLength _ (by decide)) (by decide) limitedInputReasonable
      (by decide) limitedRun).2 hfull
  obtain ⟨head, tail, last, l, r, hlast, hleft, hright, maxReplacement, afterhead,
    hmax, hbounds, hafter, _, hwidth⟩ := hw
  have hm : maxReplacement = maxMarker := stringExt (hmax.trans (by
    have hu : (ops.codeunitSize (ops.codeunitType quotes) ==
        JuliaLean.base.int.lit .i64 1) = true := rfl
    simpa only [hu, ite_true, maxMarkerInput, skipText, show.lit] using maxMarkerBytes))
  subst maxReplacement
  change stringTruncateBoundaries tops truncModeOps quotes 18 maxMarker ⟨.center⟩ =
    some (.ok (some (head, tail))) at hbounds
  rw [bounds] at hbounds
  cases hbounds
  have hlast' : ops.lastindex quotes = .ok (i 82) := rfl
  rw [hlast'] at hlast
  cases hlast
  have hafter' : JuliaLean.base.strings.basic.nextindOne ops quotes (i 1) = .ok (i 2) := rfl
  rw [hafter'] at hafter
  cases hafter
  have hl : printQuotedView ops cio witnessUnicode digits (.plain ()) quotes (i 1) (i 1)
      start = .ok () (⟨endpoint, 0⟩ : Rec) := rfl
  change printQuotedView ops cio witnessUnicode digits (.plain ()) quotes (i 1) (i 1)
    start = _ at hleft
  rw [hl] at hleft
  cases hleft
  have hr : printQuotedView ops cio witnessUnicode digits (.plain ()) quotes (i 82) (i 82)
      start = .ok () (⟨endpoint, 0⟩ : Rec) := rfl
  change printQuotedView ops cio witnessUnicode digits (.plain ()) quotes (i 82) (i 82)
    start = _ at hright
  rw [hr] at hright
  cases hright
  have hm : (" ⋯ " ++ toString ((i 82).val - (i 2).val) ++ " " ++ "bytes" ++ " ⋯ ").toUTF8.toList =
      marker := by
    have hn : (i 82).val - (i 2).val = (80 : Int) := rfl
    rw [hn]
    exact markerBytes
  change displayCols witnessUnicode (endpoint ++ _ ++ endpoint) ≤ 20 at hwidth
  have hu : (ops.codeunitSize (ops.codeunitType quotes) ==
      JuliaLean.base.int.lit .i64 1) = true := rfl
  simp only [hu, ite_true] at hwidth
  rw [hm] at hwidth
  change displayCols witnessUnicode expected.bytes ≤ 20 at hwidth
  rw [quoteWidth] at hwidth
  omega

end LimitedWitness
end OpenBatch

theorem EscapeAsciiOutputReasonable_proven : EscapeAsciiOutputReasonable :=
  EscapeAsciiOutputReasonable_weaken (asciiEscapeFromDigits asciiDigitsBridge)

theorem EscapeAsciiOutput_proven : EscapeAsciiOutput :=
  asciiEscapeFromDigits asciiDigitsBridge

end JuliaLean.Proofs.base.strings.io

/-! ## Exact `IOBuffer` byte writes for the character-vector tier

These buffer lemmas follow the compiled `errorshow` proofs of `ensureroom`, `resize` and
`takestring` on an appendable buffer; `writeByte` is added in the same style. -/

namespace JuliaLean.Derived.StringsIOBuffer

open JuliaLean JuliaLean.base.iobuffer JuliaLean.base.show JuliaLean.base.strings.io

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem cbIVal (x : Int) (hlo : -2 ^ 63 ≤ x) (hhi : x ≤ 2 ^ 63 - 1) :
    (i x).val = x :=
  wrapInt_of_inRange .i64 x ⟨hlo, hhi⟩

theorem cbUVal (x : Int) (hlo : 0 ≤ x) (hhi : x ≤ 2 ^ 64 - 1) :
    (u x).val = x :=
  wrapInt_of_inRange .u64 x ⟨hlo, hhi⟩

theorem cbIAdd (a b : Int) : i a + i b = i (a + b) := by
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 a + wrapInt .i64 b) = wrapInt .i64 (a + b)
  simp only [wrapInt, IntTy.signed, IntTy.bits, ↓reduceIte]
  omega

theorem cbISub (a b : Int) : i a - i b = i (a - b) := by
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 a - wrapInt .i64 b) = wrapInt .i64 (a - b)
  simp only [wrapInt, IntTy.signed, IntTy.bits, ↓reduceIte]
  omega

theorem cbINeg (a : Int) : -i a = i (-a) := by
  apply Subtype.ext
  change wrapInt .i64 (-wrapInt .i64 a) = wrapInt .i64 (-a)
  simp only [wrapInt, IntTy.signed, IntTy.bits, ↓reduceIte]
  omega

theorem cbURemI (a : Int) (hlo : 0 ≤ a) (hhi : a < 2 ^ 63) :
    JInt.rem .i64 (u a) = i a := by
  unfold JInt.rem
  rw [cbUVal a hlo (by omega)]
  rfl

theorem cbBitLengthBound (fuel n : Nat) : bitLength fuel n ≤ fuel := by
  induction fuel generalizing n with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    simp only [bitLength]
    split
    · omega
    · exact Nat.add_le_add_right (ih (n / 2)) 1

def cbBuf (bytes : List UInt8) (used : Nat) : BufferState :=
  { data := bytes, isMemory := true, reinit := false, readable := true,
    writable := true, seekable := true, append := false, size := i used,
    maxsize := imaxval, ptr := i (used + 1), offset := i 0, mark := i (-1) }

theorem cbGetOffset (bytes : List UInt8) (used : Nat) :
    getOffset (cbBuf bytes used) = i 0 := rfl

theorem cbGetCompacted (bytes : List UInt8) (used : Nat) :
    getCompacted (cbBuf bytes used) = i 0 := rfl

theorem cbUsedSpan (bytes : List UInt8) (used : Nat) :
    getUsedSpan (cbBuf bytes used) = .ok (i 1, i used) := rfl

theorem cbIMulThree (a : Int) : i a * i 3 = i (a * 3) := by
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 a * wrapInt .i64 3) = wrapInt .i64 (a * 3)
  simp only [wrapInt, IntTy.signed, IntTy.bits, ↓reduceIte]
  omega

theorem cbGrowthCalc (n p : Int) (hn0 : 0 ≤ n) (hn1 : n < 2 ^ 62)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 72057594037927936) :
    n ≤ (if n > (imaxval - (i p * i 3 + i (n.tdiv 8))).val then imaxval
      else i n + (i p * i 3 + i (n.tdiv 8))).val := by
  have hdiv : n.tdiv 8 = n / 8 := Int.tdiv_eq_ediv_of_nonneg hn0
  rw [cbIMulThree, cbIAdd]
  have hsum0 : -2 ^ 63 ≤ n + (p * 3 + n.tdiv 8) := by rw [hdiv]; omega
  have hsum1 : n + (p * 3 + n.tdiv 8) ≤ 2 ^ 63 - 1 := by rw [hdiv]; omega
  split
  · change n ≤ 2 ^ 63 - 1
    omega
  · rw [cbIAdd, cbIVal _ hsum0 hsum1, hdiv]
    omega

theorem cbPowerBounds (e : Nat) (he : e ≤ 56) :
    0 ≤ (2 : Int) ^ e ∧ (2 : Int) ^ e ≤ 72057594037927936 := by
  have hp : 2 ^ e ≤ (72057594037927936 : Nat) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) he
  constructor
  · have hh : 0 ≤ (↑(2 ^ e : Nat) : Int) := Int.natCast_nonneg _
    simpa only [Int.natCast_pow, Int.cast_ofNat_Int] using hh
  · have hh := Int.ofNat_le.mpr hp
    simpa only [Int.natCast_pow, Int.cast_ofNat_Int] using hh

theorem cbOverallocationInt (value : I) (hn0 : 0 ≤ value.val) (hn1 : value.val < 2 ^ 62) :
    value.val ≤ (overallocation value).val := by
  have hv : i value.val = value := by
    apply Subtype.ext
    exact wrapInt_of_inRange .i64 value.val value.property
  have hbits := cbBitLengthBound 64 value.val.toNat
  have he : bitLength 64 value.val.toNat * 7 / 8 ≤ 56 := by omega
  have hp := cbPowerBounds _ he
  have hcalc := cbGrowthCalc value.val _ hn0 hn1 hp.1 hp.2
  unfold overallocation
  simp only [show ¬ value.val < 0 from by omega, ite_false]
  simpa only [hv] using hcalc

theorem cbOverallocation (n : Nat) (hn : n < 2 ^ 62) :
    (n : Int) ≤ (overallocation (i n)).val := by
  have hnval : (i n).val = n := cbIVal _ (by omega) (by omega)
  have h := cbOverallocationInt (i n) (by rw [hnval]; omega) (by rw [hnval]; omega)
  simpa only [hnval] using h

theorem cbIMinRight (a b : I) (h : b.val ≤ a.val) : imin a b = b := by
  unfold imin
  split
  · rfl
  · apply Subtype.ext
    omega

theorem cbIMinLeft (a b : I) (h : a.val ≤ b.val) : imin a b = a := by
  unfold imin
  rw [ite_eq_right (by omega)]

theorem cbIMaxRight (a b : I) (h : a.val ≤ b.val) : imax a b = b := by
  unfold imax
  rw [ite_eq_right (by omega)]

theorem cbIMaxLeft (a b : I) (h : b.val ≤ a.val) : imax a b = a := by
  unfold imax
  split
  · rfl
  · apply Subtype.ext
    omega

theorem cbRangeLength (n : Nat) (hn : n < 2 ^ 63) : rangeLength (i 1) (i n) = i n := by
  have hnval := cbIVal n (by omega) (by omega)
  unfold rangeLength
  rw [hnval]
  change (if (n : Int) < 1 then i 0 else i n - i 1 + i 1) = i n
  split
  · have : n = 0 := by omega
    subst n
    rfl
  · rw [cbISub, cbIAdd, Int.sub_add_cancel]

theorem cbSlice (data : List UInt8) (n : Nat) : slice data 1 n = data.take n := by
  simp only [slice, Int.sub_self, Int.toNat_zero, List.drop_zero, Int.sub_add_cancel,
    Int.toNat_natCast]

theorem cbCopyTo (data : List UInt8) (n cap : Nat) (hn : n ≤ data.length)
    (hc : n ≤ cap) (hn64 : n < 2 ^ 63) :
    copyto (List.replicate cap 0) (i 1) data (i 1) (i n) =
      .ok (data.take n ++ List.replicate (cap - n) 0) := by
  have hnval := cbIVal n (by omega) (by omega)
  unfold copyto
  rw [hnval]
  change (if (n : Int) = 0 then _ else if (n : Int) < 0 then _ else if _ then _ else _) = _
  by_cases hz : n = 0
  · subst n
    simp only [Int.natCast_zero, ↓reduceIte, List.take_zero, Nat.sub_zero, List.nil_append]
  · have hnpos : ¬ (n : Int) = 0 := by omega
    have hnnonneg : ¬ (n : Int) < 0 := by omega
    simp only [hnpos, hnnonneg, ↓reduceIte]
    have hbound : 1 ≤ (i 1).val ∧ (i 1).val + (n : Int) - 1 ≤ (List.replicate cap (0 : UInt8)).length ∧
        1 ≤ (i 1).val ∧ (i 1).val + (n : Int) - 1 ≤ data.length := by
      change 1 ≤ (1 : Int) ∧ 1 + (n : Int) - 1 ≤ (List.replicate cap (0 : UInt8)).length ∧
        1 ≤ (1 : Int) ∧ 1 + (n : Int) - 1 ≤ data.length
      simp only [List.length_replicate]
      omega
    rw [ite_eq_left hbound]
    have hsum : (i 1).val + (n : Int) - 1 = n := by change 1 + (n : Int) - 1 = n; omega
    have hsum' : (i 1).val - 1 + (n : Int) = n := by change 1 - 1 + (n : Int) = n; omega
    rw [hsum, hsum']
    change Except.ok ([] ++ slice data 1 n ++ (List.replicate cap 0).drop n) = _
    rw [cbSlice, List.nil_append, List.drop_replicate]

theorem cbRunBind {ε σ α β : Type} (action : EStateM ε σ α)
    (next : α → EStateM ε σ β) (state : σ) :
    EStateM.run (EStateM.bind action next) state =
      match action.run state with
      | .ok value state => (next value).run state
      | .error error state => .error error state := by rfl

theorem cbRunPure {ε σ α : Type} (value : α) (state : σ) :
    EStateM.run (EStateM.pure value : EStateM ε σ α) state = .ok value state := rfl

theorem cbRunGet {ε σ : Type} (state : σ) :
    (get : EStateM ε σ σ).run state = .ok state state := rfl

theorem cbRunSet {ε σ : Type} (state old : σ) :
    EStateM.run (EStateM.set state : EStateM ε σ PUnit) old = .ok ⟨⟩ state := rfl

theorem cbResizeExactOk (state : BufferState) (capacity a b : I)
    (fresh out : List UInt8)
    (hspan : getUsedSpan state = .ok (a, b))
    (hsimilar : similarData state capacity = .ok fresh)
    (hcapacity : capacity.val ≠ 0)
    (hcopy : (if (rangeLength a b).val = 0 then Except.ok fresh
      else copyto fresh (i 1) state.data a (rangeLength a b)) = .ok out) :
    (resize capacity true).run state = .ok ()
      { state with
        data := out
        offset := -getCompacted state - (a - i 1 - getOffset state)
        ptr := state.ptr - (a - i 1)
        size := rangeLength a b } := by
  simp only [resize, bind, pure, set, cbRunBind, cbRunGet, cbRunPure, cbRunSet,
    ite_true, hspan, lift, hsimilar, hcapacity, ite_false]
  by_cases hz : (rangeLength a b).val = 0
  · have hfresh : fresh = out := by
      simpa only [hz, ite_true, Except.ok.injEq] using hcopy
    subst out
    simp only [hz, ite_true, bind, pure, set, cbRunBind, cbRunPure, cbRunSet]
  · have hcopied : copyto fresh (i 1) state.data a (rangeLength a b) = .ok out := by
      simpa only [hz, ite_false] using hcopy
    simp only [hz, ite_false, hcopied, lift, bind, pure, set, cbRunBind, cbRunPure, cbRunSet]

theorem cbResizeRaw (data : List UInt8) (used : Nat) (capacity : I)
    (hu : used ≤ data.length) (hcap : used ≤ capacity.val.toNat) (hpos : 0 < capacity.val) :
    (resize capacity true).run (cbBuf data used) =
      .ok () (cbBuf (data.take used ++ List.replicate (capacity.val.toNat - used) 0) used) := by
  have hamax := capacity.property.2
  have hatoNat : (capacity.val.toNat : Int) = capacity.val := Int.toNat_of_nonneg (by omega)
  have hused : used < 2 ^ 63 := by
    change capacity.val ≤ 2 ^ 63 - 1 at hamax
    omega
  have hsimilar : similarData (cbBuf data used) capacity =
      .ok (List.replicate capacity.val.toNat 0) := by
    simp only [similarData, cbBuf, ite_true, stringMemory,
      Int.not_lt.mpr (show 0 ≤ capacity.val by omega), ite_false]
  have hrange := cbRangeLength used hused
  have hcopy : (if (rangeLength (i 1) (i used)).val = 0 then
      Except.ok (List.replicate capacity.val.toNat 0)
      else copyto (List.replicate capacity.val.toNat 0) (i 1) data (i 1)
        (rangeLength (i 1) (i used))) =
      .ok (data.take used ++ List.replicate (capacity.val.toNat - used) 0) := by
    rw [hrange, cbIVal _ (by omega) (by omega)]
    by_cases hz : used = 0
    · subst used
      simp only [Int.natCast_zero, ite_true, List.take_zero, Nat.sub_zero, List.nil_append]
    · rw [ite_eq_right (by omega : ¬ (used : Int) = 0)]
      exact cbCopyTo data used _ hu hcap hused
  have hrun := cbResizeExactOk (cbBuf data used) capacity (i 1) (i used)
    (List.replicate capacity.val.toNat 0)
    (data.take used ++ List.replicate (capacity.val.toNat - used) 0)
    (cbUsedSpan data used) hsimilar (by omega) hcopy
  simp only [cbGetOffset, cbGetCompacted, hrange, cbISub, cbINeg,
    Int.sub_self, Int.sub_zero, Int.neg_zero] at hrun
  simpa only [cbBuf, cbISub, Int.sub_zero] using hrun

theorem cbResizePick (state : BufferState) (requested : I) :
    (resize requested false).run state =
      (resize (imin state.maxsize (overallocation requested)) true).run state := by
  simp only [resize, bind, pure, set, cbRunBind, cbRunGet, Bool.false_eq_true, ite_false, ite_true]

theorem cbResize (data : List UInt8) (used requested : Nat)
    (hu : used ≤ data.length) (hur : used ≤ requested) (hr : requested < 2 ^ 62) :
    (resize (i requested) false).run (cbBuf data used) =
      .ok () (cbBuf (data.take used ++
        List.replicate ((overallocation (i requested)).val.toNat - used) 0) used) := by
  have ha := cbOverallocation requested hr
  have hamax := (overallocation (i requested)).property.2
  have hapos : 0 < (overallocation (i requested)).val := by
    by_cases hz : requested = 0
    · subst requested
      decide
    · omega
  have hcap : used ≤ (overallocation (i requested)).val.toNat := by omega
  rw [cbResizePick]
  simp only [show (cbBuf data used).maxsize = imaxval from rfl,
    cbIMinRight imaxval (overallocation (i requested)) hamax]
  exact cbResizeRaw data used _ hu hcap hapos

theorem cbAvailable (data : List UInt8) (used : Nat) (hu : used ≤ data.length)
    (hc : data.length < 2 ^ 63) :
    imin (i data.length - ((cbBuf data used).ptr - i 1))
      ((cbBuf data used).maxsize - ((cbBuf data used).ptr - i 1 - getOffset (cbBuf data used))) =
      i ((data.length : Int) - used) := by
  change imin (i data.length - (i ((used : Int) + 1) - i 1))
    (imaxval - (i ((used : Int) + 1) - i 1 - i 0)) = _
  simp only [cbISub, Int.add_sub_cancel, Int.sub_zero, imaxval]
  apply cbIMinLeft
  rw [cbIVal _ (by omega) (by omega), cbIVal _ (by omega) (by omega)]
  omega

theorem cbRoomEnough (data : List UInt8) (used count : Nat)
    (henough : used + count ≤ data.length) (hc : data.length < 2 ^ 63) :
    (ensureroom (u count)).run (cbBuf data used) = .ok () (cbBuf data used) := by
  have hav := cbAvailable data used (by omega) hc
  have hrem := cbURemI count (by omega) (by omega)
  simp only [ensureroom, bind, pure, set, cbRunBind, cbRunGet]
  simp only [show (cbBuf data used).writable = true from rfl,
    show (cbBuf data used).reinit = false from rfl,
    show (cbBuf data used).append = false from rfl,
    Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
  simp only [show (cbBuf data used).data = data from rfl]
  rw [hav, hrem]
  rw [cbIVal _ (by omega) (by omega), cbIVal _ (by omega) (by omega)]
  rw [ite_eq_right (by omega)]
  rfl

theorem cbToIValue (value : I) : toI value.val = .ok value := by
  unfold toI JInt.convert
  rw [dite_eq_left value.property]

theorem cbToI (n : Nat) (hn : n < 2 ^ 63) : toI n = .ok (i n) := by
  have hv := cbIVal n (by omega) (by omega)
  have h := cbToIValue (i n)
  simpa only [hv] using h

theorem cbRoomSlow (data : List UInt8) (used count : Nat)
    (hu : used ≤ data.length) (hc : data.length < 2 ^ 63) (ht : used + count < 2 ^ 62) :
    (ensureroomSlowpath (u count) (i ((data.length : Int) - used))).run (cbBuf data used) =
      (resize (i (used + count)) false).run (cbBuf data used) := by
  have hcount : count < 2 ^ 63 := by omega
  have hconvert : toI (u count).val = .ok (i count) := by
    rw [cbUVal _ (by omega) (by omega)]
    exact cbToI count hcount
  have hdesired : i data.length + i count - i ((data.length : Int) - used) =
      i (used + count) := by
    rw [cbIAdd, cbISub]
    apply congrArg i
    omega
  simp only [ensureroomSlowpath, bind, pure, set, cbRunBind, cbRunGet, cbUsedSpan, lift, cbRunPure]
  simp only [show i 1 - i 1 = i 0 from rfl, show (i 0).val = (0 : Int) from rfl,
    show ¬ (0 : Int) ≥ 32 from by decide, false_and, ite_false]
  rw [hconvert]
  simp only [lift, bind, pure, set, cbRunPure, cbRunBind]
  simp only [show (cbBuf data used).data = data from rfl,
    show (cbBuf data used).maxsize = imaxval from rfl]
  rw [hdesired]
  rw [cbIVal ((used : Int) + count) (by omega) (by omega)]
  rw [ite_eq_right (by change ¬ ((used : Int) + count) > (2 ^ 63 - 1 : Int); omega)]

theorem cbRoom (data : List UInt8) (used count : Nat)
    (hu : used ≤ data.length) (hc : data.length < 2 ^ 63) (ht : used + count < 2 ^ 62) :
    ∃ grown : List UInt8,
      (ensureroom (u count)).run (cbBuf data used) = .ok () (cbBuf grown used) ∧
      grown.take used = data.take used ∧ used + count ≤ grown.length ∧ grown.length < 2 ^ 63 := by
  by_cases enough : used + count ≤ data.length
  · exact ⟨data, cbRoomEnough data used count enough hc, rfl, enough, hc⟩
  · let cap := (overallocation (i ((used : Int) + (count : Int)))).val.toNat
    let grown := data.take used ++ List.replicate (cap - used) 0
    have ha : ((used : Int) + (count : Int)) ≤
        (overallocation (i ((used : Int) + (count : Int)))).val := by
      simpa only [Int.natCast_add] using cbOverallocation (used + count) ht
    have hamax := (overallocation (i ((used : Int) + (count : Int)))).property.2
    have ha0 : 0 ≤ (overallocation (i ((used : Int) + (count : Int)))).val := by omega
    have hcap : used + count ≤ cap := by dsimp [cap]; omega
    have hcap64 : cap < 2 ^ 63 := by dsimp [cap]; change _ ≤ 2 ^ 63 - 1 at hamax; omega
    have hlen : grown.length = cap := by
      dsimp [grown]
      rw [List.length_append, List.length_take_of_le hu, List.length_replicate]
      omega
    refine ⟨grown, ?_, ?_, by rw [hlen]; exact hcap, by rw [hlen]; exact hcap64⟩
    · have hav := cbAvailable data used hu hc
      simp only [ensureroom, bind, pure, set, cbRunBind, cbRunGet, cbRunPure,
        show (cbBuf data used).writable = true from rfl,
        show (cbBuf data used).reinit = false from rfl,
        show (cbBuf data used).append = false from rfl,
        show (cbBuf data used).data = data from rfl,
        Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
      rw [hav]
      rw [cbURemI count (by omega) (by omega)]
      rw [cbIVal _ (by omega) (by omega), cbIVal _ (by omega) (by omega)]
      rw [ite_eq_left (by omega)]
      rw [cbRoomSlow data used count hu hc ht]
      simpa only [grown, cap, Int.natCast_add] using cbResize data used (used + count) hu (by omega) ht
    · have hlt : (data.take used).length = used := List.length_take_of_le hu
      simpa only [hlt] using
        (List.take_append_length (l₁ := data.take used) (l₂ := List.replicate (cap - used) 0))

theorem cbTakeString (data : List UInt8) (used : Nat) (hu : used < 2 ^ 63) :
    ∃ final, takestring.run (cbBuf data used) = .ok (data.take used) final := by
  simp only [takestring, bind, pure, set, cbRunBind, cbRunGet,
    show (cbBuf data used).isMemory = true from rfl,
    show (cbBuf data used).reinit = false from rfl,
    show (cbBuf data used).writable = true from rfl,
    Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
  rw [cbUsedSpan]
  simp only [lift, bind, pure, set, cbRunPure, cbRunBind, cbRunSet]
  rw [cbRangeLength used hu, cbIVal _ (by omega) (by omega)]
  by_cases hz : used = 0
  · subst used
    simp only [Int.natCast_zero, ite_true, List.take_zero]
    exact ⟨_, rfl⟩
  · rw [ite_eq_right (by omega : ¬(used : Int) = 0)]
    simp only [show (cbBuf data used).data = data from rfl,
      show (i 1).val = (1 : Int) from rfl, cbSlice]
    exact ⟨_, rfl⟩

/-- `write(io, a::UInt8)` after `ensureroom` left an appendable buffer `next` with room. -/
theorem cbWriteByteRun (value : UInt8) (initial next : BufferState) (out : List UInt8)
    (hroom : (ensureroom (u 1)).run initial = .ok () next)
    (happend : next.append = false)
    (hbound : ¬ (next.ptr - getOffset next).val > next.maxsize.val)
    (hset : setChecked next.data next.ptr value = .ok out) :
    (writeByte value).run initial = .ok (i 1)
      { next with data := out, size := imax next.size next.ptr, ptr := next.ptr + i 1 } := by
  unfold writeByte
  simp only [bind]
  rw [cbRunBind, hroom]
  simp only []
  rw [cbRunBind, cbRunGet]
  simp only []
  rw [happend]
  simp only [Bool.false_eq_true, ite_false]
  split
  · rename_i hbad
    exact absurd hbad hbound
  · try simp only [pure, set, bind]
    rw [cbRunBind, hset]
    simp only [lift, pure]
    rw [cbRunPure]
    simp only []
    rw [cbRunBind, cbRunSet]
    rfl

theorem cbUpdatedByte (grown out : List UInt8) (used : Nat) (ht : used + 1 < 2 ^ 62) :
    { (cbBuf grown used) with
      data := out
      size := imax (cbBuf grown used).size (cbBuf grown used).ptr
      ptr := (cbBuf grown used).ptr + i 1 } = cbBuf out (used + 1) := by
  have hsize : imax (i used) (i ((used : Int) + 1)) = i ((used : Int) + 1) := by
    apply cbIMaxRight
    rw [cbIVal _ (by omega) (by omega), cbIVal _ (by omega) (by omega)]
    omega
  simp only [cbBuf, hsize, cbIAdd,
    show ((used + 1 : Nat) : Int) = (used : Int) + 1 from by omega]

theorem cbSetTake (grown : List UInt8) (used : Nat) (value : UInt8) (h : used < grown.length) :
    (grown.set used value).take (used + 1) = grown.take used ++ [value] := by
  induction grown generalizing used with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons x rest ih =>
    cases used with
    | zero => rfl
    | succ n =>
      have hn : n < rest.length := by
        simp only [List.length_cons] at h
        omega
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      rw [ih n hn]

/-- One byte appended to an appendable buffer, growing its storage when it is full. -/
theorem cbByte (value : UInt8) (data : List UInt8) (used : Nat)
    (hu : used ≤ data.length) (hc : data.length < 2 ^ 63) (ht : used + 1 < 2 ^ 62) :
    ∃ output : List UInt8,
      (writeByte value).run (cbBuf data used) = .ok (i 1) (cbBuf output (used + 1)) ∧
      output.take (used + 1) = data.take used ++ [value] ∧
      used + 1 ≤ output.length ∧ output.length < 2 ^ 63 := by
  obtain ⟨grown, hroom, hprefix, henough, hcap⟩ := cbRoom data used 1 hu hc ht
  have hlt : used < grown.length := by omega
  refine ⟨grown.set used value, ?_, ?_, ?_, ?_⟩
  · have hptr : ((cbBuf grown used).ptr - getOffset (cbBuf grown used)).val =
        (used : Int) + 1 := by
      rw [cbGetOffset]
      change (i ((used : Int) + 1) - i 0).val = _
      rw [cbISub, Int.sub_zero, cbIVal _ (by omega) (by omega)]
    have hbound : ¬ ((cbBuf grown used).ptr - getOffset (cbBuf grown used)).val >
        (cbBuf grown used).maxsize.val := by
      rw [hptr]
      change ¬ ((used : Int) + 1) > (2 ^ 63 - 1 : Int)
      omega
    have hset : setChecked (cbBuf grown used).data (cbBuf grown used).ptr value =
        .ok (grown.set used value) := by
      change setChecked grown (i ((used : Int) + 1)) value = _
      unfold setChecked
      rw [cbIVal _ (by omega) (by omega)]
      rw [ite_eq_left (by omega)]
      have he : ((used : Int) + 1 - 1).toNat = used := by omega
      rw [he]
    have hrun := cbWriteByteRun value (cbBuf data used) (cbBuf grown used)
      (grown.set used value) hroom rfl hbound hset
    rw [cbUpdatedByte grown (grown.set used value) used ht] at hrun
    exact hrun
  · rw [cbSetTake grown used value hlt, hprefix]
  · rw [List.length_set]
    omega
  · rw [List.length_set]
    exact hcap

end JuliaLean.Derived.StringsIOBuffer

namespace JuliaLean.Proofs.base.strings.io

open JuliaLean JuliaLean.base JuliaLean.base.show JuliaLean.base.strings.io
open JuliaLean.Reasonable JuliaLean.Proofs.base.int
open JuliaLean.Derived.StringsIOBuffer (cbBuf cbByte cbTakeString)

/-- Rewriting with this equation avoids a kernel definitional check between a monadic action
applied to a concrete buffer and its `EStateM.run` form, which would evaluate the action. -/
private theorem characterRunApply {ε σ α : Type} (action : EStateM ε σ α) (state : σ) :
    EStateM.run action state = action state := rfl

private def characterByteStep {E : Type} (byte : UInt8) (count : iobuffer.I) :
    BufferShowM E (ForInStep iobuffer.I) := do
  let written ← liftBuffer (iobuffer.writeByte byte)
  pure (.yield (int.add count written))

private theorem characterByteConsRun {E : Type} (byte : UInt8) (bytes : List UInt8)
    (count wrote : iobuffer.I) (state next : iobuffer.BufferState)
    (hwrite : iobuffer.writeByte byte state = .ok wrote next) :
    (forIn (byte :: bytes) count (characterByteStep (E := E))) state =
      (forIn bytes (int.add count wrote) (characterByteStep (E := E))) next := by
  simp only [List.forIn_cons, characterByteStep, liftBuffer, hwrite, Bind.bind, EStateM.bind,
    Pure.pure, EStateM.pure]

set_option maxRecDepth 4096 in
private theorem characterByteLoop {E : Type} (bytes data : List UInt8) (used : Nat)
    (count : iobuffer.I) (hu : used ≤ data.length) (hc : data.length < 2 ^ 63)
    (ht : used + bytes.length < 2 ^ 62) :
    ∃ nextCount output,
      (forIn bytes count (characterByteStep (E := E))) (cbBuf data used) =
        .ok nextCount (cbBuf output (used + bytes.length)) ∧
      output.take (used + bytes.length) = data.take used ++ bytes ∧
      used + bytes.length ≤ output.length ∧ output.length < 2 ^ 63 := by
  induction bytes generalizing data used count with
  | nil =>
    refine ⟨count, data, ?_, ?_, ?_, hc⟩
    · simp only [List.forIn_nil, List.length_nil, Nat.add_zero, Pure.pure, EStateM.pure]
    · simp only [List.length_nil, Nat.add_zero, List.append_nil]
    · simp only [List.length_nil, Nat.add_zero]
      exact hu
  | cons byte bytes ih =>
    have ht1 : used + 1 < 2 ^ 62 := by
      simp only [List.length_cons] at ht
      omega
    obtain ⟨mid, hwrite, hpre, hlen, hcap⟩ := cbByte byte data used hu hc ht1
    rw [characterRunApply] at hwrite
    have ht' : used + 1 + bytes.length < 2 ^ 62 := by
      simp only [List.length_cons] at ht
      omega
    obtain ⟨nextCount, output, hrest, hpre', hlen', hcap'⟩ :=
      ih mid (used + 1) (int.add count (iobuffer.i 1)) (by omega) hcap ht'
    have he : used + 1 + bytes.length = used + (byte :: bytes).length := by
      simp only [List.length_cons]
      omega
    rw [he] at hrest hpre' hlen'
    refine ⟨nextCount, output, ?_, ?_, hlen', hcap'⟩
    · rw [characterByteConsRun byte bytes count _ _ _ hwrite]
      exact hrest
    · rw [hpre', hpre]
      simp only [List.append_assoc, List.singleton_append]

private theorem characterPrint {E V : Type} (ds : JInt64 × JInt64) (char : JChar)
    (data : List UInt8) (used : Nat) (hu : used ≤ data.length) (hc : data.length < 2 ^ 63)
    (ht : used + (charUtf8Bytes char).length < 2 ^ 62) :
    ∃ output,
      printChar (bufferCharIO (E := E) (V := V) ds) (.plain ()) char (cbBuf data used) =
        .ok () (cbBuf output (used + (charUtf8Bytes char).length)) ∧
      output.take (used + (charUtf8Bytes char).length) = data.take used ++ charUtf8Bytes char ∧
      used + (charUtf8Bytes char).length ≤ output.length ∧ output.length < 2 ^ 63 := by
  obtain ⟨count, output, hloop, hpre, hlen, hcap⟩ :=
    characterByteLoop (E := E) (charUtf8Bytes char) data used (int.lit .i64 0) hu hc ht
  refine ⟨output, ?_, hpre, hlen, hcap⟩
  have hw : writeChar (bufferCharIO (E := E) (V := V) ds) (.plain ()) char (cbBuf data used) =
      .ok count (cbBuf output (used + (charUtf8Bytes char).length)) := by
    change EStateM.bind
      (forIn (charUtf8Bytes char) (int.lit .i64 0) (characterByteStep (E := E)))
      (fun n => pure n) (cbBuf data used) = _
    simp only [EStateM.bind, hloop, Pure.pure, EStateM.pure]
  unfold printChar
  simp only [Bind.bind, EStateM.bind, hw, Pure.pure, EStateM.pure]

open iobuffer in
private def roundtripWriteBody (bytes : List UInt8) (next : BufferState) : M I := do
  let size := next.size
  let ptr := if next.append then size + i 1 else next.ptr
  let start := ptr - i 1
  let inner := imin (i next.data.length - start) (next.maxsize - (start - getOffset next))
  let count := imax (i 0) (JInt.rem .i64 (uminU (u bytes.length) (JInt.rem .u64 inner)))
  let data ← lift (writeAt next.isMemory next.data ptr (bytes.take count.val.toNat))
  set { next with
    data := data
    size := imax size (start + count)
    ptr := if next.append then next.ptr else ptr + count }
  return count

open iobuffer JuliaLean.Derived.StringsIOBuffer in
private theorem roundtripAfterRoom {α : Type} (n : U) (state next : BufferState)
    (h : (ensureroom n).run state = .ok () next) (f : BufferState → M α) :
    ((ensureroom n >>= fun _ => get >>= f) : M α).run state = (f next).run next := by
  simp only [Bind.bind, cbRunBind, h, cbRunGet] <;> rfl

open iobuffer in
private theorem roundtripWriteStart (bytes : List UInt8) (state next : BufferState)
    (h : (ensureroom (u bytes.length)).run state = .ok () next) :
    (unsafeWrite bytes).run state = (roundtripWriteBody bytes next).run next :=
  roundtripAfterRoom (u bytes.length) state next h (roundtripWriteBody bytes)

set_option maxRecDepth 20000 in
open iobuffer JuliaLean.Derived.StringsIOBuffer in
private theorem roundtripBulkWrite (bytes data : List UInt8) (used : Nat)
    (hu : used ≤ data.length) (hc : data.length < 2 ^ 63)
    (ht : used + bytes.length < 2 ^ 62) :
    ∃ out, (iobuffer.unsafeWrite bytes).run (cbBuf data used) =
      .ok (iobuffer.i bytes.length) (cbBuf out (used + bytes.length)) ∧
      out.take (used + bytes.length) = data.take used ++ bytes ∧
      used + bytes.length ≤ out.length ∧ out.length < 2 ^ 63 := by
  obtain ⟨grown, hroom, hpre, hsize, hcap⟩ := cbRoom data used bytes.length hu hc ht
  let out := grown.take used ++ bytes ++ grown.drop (used + bytes.length)
  have hg : used ≤ grown.length := by omega
  have hv : (i bytes.length).val = bytes.length := cbIVal _ (by omega) (by omega)
  have hptr : (i ((used : Int) + 1)).val = (used : Int) + 1 := cbIVal _ (by omega) (by omega)
  have hav := cbAvailable grown used hg hcap
  have hn : (u (bytes.length : Int)).val = bytes.length := cbUVal _ (by omega) (by omega)
  have hrem : JInt.rem .u64 (i ((grown.length : Int) - used)) =
      u ((grown.length : Int) - used) := by
    unfold JInt.rem
    rw [cbIVal _ (by omega) (by omega)]
    rfl
  have hmin : uminU (u bytes.length) (u ((grown.length : Int) - used)) = u bytes.length := by
    unfold uminU
    rw [hn, cbUVal _ (by omega) (by omega)]
    exact if_neg (by omega)
  have hwrite : writeAt true grown (i ((used : Int) + 1)) bytes = .ok out := by
    unfold writeAt
    by_cases hzero : bytes.length = 0
    · rw [if_pos hzero]
      have hempty := List.length_eq_zero_iff.mp hzero
      simp only [out, hempty, List.append_nil, List.length_nil, Nat.add_zero,
        List.take_append_drop]
    · rw [if_neg hzero, if_pos (by rw [hptr]; omega), hptr]
      simp only [Int.add_sub_cancel, Int.toNat_natCast, ← Int.natCast_add, out]
  have hend : (i ((used : Int) + bytes.length)).val = (used : Int) + bytes.length :=
    cbIVal _ (by omega) (by omega)
  have hmax : imax (i used) (i ((used : Int) + bytes.length)) = i ((used : Int) + bytes.length) := by
    apply cbIMaxRight
    rw [hend, cbIVal _ (by omega) (by omega)]
    omega
  have hout : out.length = grown.length := by
    simp only [out, List.length_append, List.length_drop, List.length_take_of_le hg]
    omega
  refine ⟨out, ?_, ?_, by omega, by omega⟩
  · rw [roundtripWriteStart bytes _ _ hroom]
    simp only [roundtripWriteBody, show (cbBuf grown used).append = false from rfl,
      show (cbBuf grown used).data = grown from rfl,
      show (cbBuf grown used).isMemory = true from rfl, Bool.false_eq_true, if_false]
    rw [hav, hrem, hmin, cbURemI _ (by omega) (by omega),
      cbIMaxRight _ _ (by rw [show (i 0).val = 0 from rfl, hv]; omega), hv,
      Int.toNat_natCast, List.take_length]
    simp only [show (cbBuf grown used).ptr = i ((used : Int) + 1) from rfl,
      hwrite, iobuffer.lift, Bind.bind, cbRunBind, Pure.pure, cbRunPure, set, MonadStateOf.set, cbRunSet]
    rw [cbISub, Int.add_sub_cancel, cbIAdd,
      show (cbBuf grown used).size = i used from rfl, hmax, cbIAdd]
    simp only [cbBuf, Int.natCast_add, Int.add_right_comm, Int.add_assoc]
  · have hlen : (grown.take used ++ bytes).length = used + bytes.length := by
      simp only [List.length_append, List.length_take_of_le hg]
    have hh := List.take_append_length (l₁ := grown.take used ++ bytes)
      (l₂ := grown.drop (used + bytes.length))
    rw [hlen, hpre] at hh
    simpa only [out, hpre] using hh

private def characterPrintStep {E V : Type} (ds : JInt64 × JInt64)
    (char : JChar) (_ : PUnit) : BufferShowM E (ForInStep PUnit) := do
  printChar (bufferCharIO (E := E) (V := V) ds) (.plain ()) char
  pure (.yield PUnit.unit)

private theorem characterPrintLoop {E V : Type} (ds : JInt64 × JInt64)
    (chars : List JChar) (data : List UInt8) (used : Nat)
    (hu : used ≤ data.length) (hc : data.length < 2 ^ 63)
    (ht : used + (charBytes chars).length < 2 ^ 62) :
    ∃ output,
      (forIn chars PUnit.unit (characterPrintStep (E := E) (V := V) ds)) (cbBuf data used) =
        .ok PUnit.unit (cbBuf output (used + (charBytes chars).length)) ∧
      output.take (used + (charBytes chars).length) = data.take used ++ charBytes chars ∧
      used + (charBytes chars).length ≤ output.length ∧ output.length < 2 ^ 63 := by
  induction chars generalizing data used with
  | nil =>
    have hnil : charBytes ([] : List JChar) = [] := rfl
    refine ⟨data, ?_, ?_, ?_, hc⟩
    · simp only [List.forIn_nil, hnil, List.length_nil, Nat.add_zero, Pure.pure, EStateM.pure]
    · simp only [hnil, List.length_nil, Nat.add_zero, List.append_nil]
    · simp only [hnil, List.length_nil, Nat.add_zero]
      exact hu
  | cons char chars ih =>
    have hcons : charBytes (char :: chars) = charUtf8Bytes char ++ charBytes chars := by
      simp only [charBytes, List.map_cons, List.flatten_cons]
    have ht' : used + (charUtf8Bytes char).length + (charBytes chars).length < 2 ^ 62 := by
      rw [hcons, List.length_append] at ht
      omega
    obtain ⟨mid, hprint, hpre, hlen, hcap⟩ :=
      characterPrint (E := E) (V := V) ds char data used hu hc (by omega)
    obtain ⟨output, hrest, hpre', hlen', hcap'⟩ :=
      ih mid (used + (charUtf8Bytes char).length) hlen hcap ht'
    have he : used + (charUtf8Bytes char).length + (charBytes chars).length =
        used + (charBytes (char :: chars)).length := by
      rw [hcons, List.length_append]
      omega
    rw [he] at hrest hpre' hlen'
    refine ⟨output, ?_, ?_, hlen', hcap'⟩
    · rw [List.forIn_cons]
      simp only [characterPrintStep, hprint, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
      exact hrest
    · rw [hpre', hpre, hcons, List.append_assoc]

set_option maxRecDepth 4096 in
private theorem characterSprintNative {E V Ty : Type} (ds : JInt64 × JInt64)
    (context : AnyOps V Ty) (hint : JInt64) (chars : List JChar)
    (hzero : 0 ≤ hint.val)
    (hlen : (charBytes chars).length ≤ 2 ^ 40) :
    sprintIOBuffer (iobuffer.bitsConversions .i64) ds context .none hint
      (fun _ (_ : Unit) =>
        forIn chars PUnit.unit (characterPrintStep (E := E) (V := V) ds)) () =
      .ok ⟨charBytes chars⟩ := by
  have hnative := hint.property
  change -9223372036854775808 ≤ hint.val ∧ hint.val ≤ 9223372036854775807 at hnative
  have hstate : appendState (List.replicate hint.val.toNat 0) 0 =
      cbBuf (List.replicate hint.val.toNat 0) 0 := by
    simp only [appendState, cbBuf, iobuffer.newBuf]
  have hnew := characterInitialBufferNative hint hzero
  rw [hstate] at hnew
  have hcap : (List.replicate hint.val.toNat (0 : UInt8)).length < 2 ^ 63 := by
    rw [List.length_replicate]
    omega
  obtain ⟨output, hrun, hprefix, _, _⟩ :=
    characterPrintLoop (E := E) (V := V) ds chars (List.replicate hint.val.toNat 0) 0
      (Nat.zero_le _) hcap (by omega)
  obtain ⟨final, htake⟩ := cbTakeString output (0 + (charBytes chars).length) (by omega)
  rw [hprefix, List.take_zero, List.nil_append] at htake
  rw [characterRunApply] at htake
  exact OpenBatch.stagedSprintNone (iobuffer.bitsConversions .i64) ds context hint
    (fun _ (_ : Unit) => forIn chars PUnit.unit (characterPrintStep (E := E) (V := V) ds)) ()
    _ _ final PUnit.unit (charBytes chars) hnew hrun htake

private theorem sprintPlainAction {E V Ty R S Args : Type}
    (ds : JInt64 × JInt64) (context : AnyOps V Ty) (hint : JInt64)
    (f : JIO Unit V → Args → BufferShowM E R)
    (g : JIO Unit V → Args → BufferShowM E S) (args : Args)
    (h : (f (.plain ()) args >>= fun _ => liftBuffer iobuffer.takestring) =
        (g (.plain ()) args >>= fun _ => liftBuffer iobuffer.takestring)) :
    sprintIOBuffer (iobuffer.bitsConversions .i64) ds context .none hint f args =
      sprintIOBuffer (iobuffer.bitsConversions .i64) ds context .none hint g args := by
  unfold sprintIOBuffer
  cases hi : newBufferState (iobuffer.bitsConversions .i64) (some hint) with
  | error error => simp only [hi, Except.mapError, Bind.bind, Except.bind]
  | ok initial =>
    simp only [hi, Except.mapError, Bind.bind, Except.bind]
    exact congrArg (fun action : BufferShowM E Bytes =>
      match action initial with
      | .ok bytes _ => (Except.ok ⟨bytes⟩ : Except (Error E) JuliaString)
      | .error error _ => .error error) h

private def characterAbstractStep {C E V : Type}
    (cops : JuliaLean.base.strings.unicode.CharOps C) (ds : JInt64 × JInt64)
    (char : C) (_ : PUnit) : BufferShowM (StrIOError E) (ForInStep PUnit) := do
  printChar (bufferCharIO (E := StrIOError E) (V := V) ds) (.plain ())
    (← ofChar (E := E) (cops.toChar char))
  pure (.yield PUnit.unit)

private theorem characterConvertedStep {C E V : Type}
    (cops : JuliaLean.base.strings.unicode.CharOps C) (ds : JInt64 × JInt64)
    (char : C) (converted : JChar) (unit : PUnit)
    (hconvert : cops.toChar char = .ok converted) :
    characterAbstractStep (E := E) (V := V) cops ds char unit =
      characterPrintStep (E := StrIOError E) (V := V) ds converted unit := by
  unfold characterAbstractStep
  rw [hconvert]
  all_goals rfl

private theorem characterConvertedLoop {C E V : Type}
    (cops : JuliaLean.base.strings.unicode.CharOps C) (ds : JInt64 × JInt64)
    (chars : List C) (converted : List JChar)
    (hconvert : Forall2 (fun c ch => cops.toChar c = .ok ch) chars converted)
    (unit : PUnit) :
    (forIn chars unit (characterAbstractStep (E := E) (V := V) cops ds)) =
      forIn converted unit (characterPrintStep (E := StrIOError E) (V := V) ds) := by
  induction chars generalizing converted unit with
  | nil =>
    have hempty : converted = [] := by
      apply List.length_eq_zero_iff.mp
      have hlen := hconvert.1
      simpa only [List.length_nil] using hlen.symm
    subst converted
    rfl
  | cons char chars ih =>
    cases converted with
    | nil =>
      have hlen := hconvert.1
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    | cons converted convertedRest =>
      have hhead : cops.toChar char = .ok converted := by
        apply hconvert.2 (char, converted)
        simp only [List.zip_cons_cons, List.mem_cons]
        exact Or.inl trivial
      have htail : Forall2 (fun c ch => cops.toChar c = .ok ch) chars convertedRest := by
        constructor
        · have hlen := hconvert.1
          simp only [List.length_cons] at hlen
          omega
        · intro pair hp
          apply hconvert.2 pair
          simp only [List.zip_cons_cons, List.mem_cons]
          apply Or.inr
          exact hp
      rw [List.forIn_cons, List.forIn_cons,
        characterConvertedStep cops ds char converted unit hhead]
      apply congrArg (fun continuation =>
        (characterPrintStep (E := StrIOError E) (V := V) ds converted unit >>= continuation))
      funext step
      cases step with
      | done unit => rfl
      | yield unit => exact ih convertedRest htail unit

private theorem characterAbstractString {C E V Ty : Type}
    (cops : JuliaLean.base.strings.unicode.CharOps C) (ds : JInt64 × JInt64)
    (context : AnyOps V Ty) (chars : List C) (converted : List JChar)
    (hchars : ReasonableInt chars.length) (hconverted : ReasonableInt converted.length)
    (hconvert : Forall2 (fun c ch => cops.toChar c = .ok ch) chars converted) :
    stringOfAbstractChars (E := E) cops ds context chars = .ok ⟨charBytes converted⟩ := by
  change chars.length ≤ 2 ^ 31 at hchars
  change converted.length ≤ 2 ^ 31 at hconverted
  have hvalue : (iobuffer.i chars.length).val = (chars.length : Int) := appendLit (by omega)
  have hzero : 0 ≤ (iobuffer.i chars.length).val := by rw [hvalue]; omega
  have hlen : (charBytes converted).length ≤ 2 ^ 40 := by
    have hwidth := charOutputLength converted
    omega
  have hrun := characterSprintNative (E := StrIOError E) ds context (iobuffer.i chars.length)
    converted hzero hlen
  have hloop := characterConvertedLoop (E := E) (V := V) cops ds chars converted hconvert PUnit.unit
  unfold stringOfAbstractChars
  refine (sprintPlainAction ds context (iobuffer.i chars.length) _ _ () ?_).trans hrun
  change ((forIn chars PUnit.unit (characterAbstractStep (E := E) (V := V) cops ds) >>=
    fun _ => pure ()) >>= fun _ => liftBuffer iobuffer.takestring) =
      (forIn converted PUnit.unit (characterPrintStep (E := StrIOError E) (V := V) ds) >>=
        fun _ => liftBuffer iobuffer.takestring)
  simp only [bind_assoc, pure_bind, hloop]

/-- All three clauses of the reasonable character-vector contract. -/
theorem CharacterVectorsReasonable_proven : CharacterVectorsReasonable := by
  constructor
  · intro chars hchars
    exact ⟨⟨charBytes chars⟩, stringOfCharsReasonable chars hchars, rfl⟩
  · constructor
    · intro C E V Ty cops ds context chars converted _ _ hchars hconverted hconvert
      exact ⟨⟨charBytes converted⟩,
        characterAbstractString cops ds context chars converted hchars hconverted hconvert, rfl⟩
    · intro chars hchars _
      exact ⟨⟨charBytes (chars.map (·.char)), expectedAnnotations 1 chars⟩,
        annotatedStringReasonable chars hchars, rfl, rfl⟩

end JuliaLean.Proofs.base.strings.io

namespace JuliaLean.Proofs.base.strings.io

open JuliaLean JuliaLean.base JuliaLean.base.show JuliaLean.base.strings.io
open JuliaLean.Reasonable JuliaLean.Proofs.base.int

/-! ## Unescape options: full contract and its reasonable tier -/

private theorem unescapeDiscardUnit {E : Type} (action : BufferShowM E Unit) :
    (do let _ ← action; pure ()) = action := by
  funext state
  simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
  cases action state with
  | ok value next => cases value; rfl
  | error error next => rfl


private theorem unescapeKeptBody {S R CU CT E V : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (cio : CharIO (BufferShowM (StrIOError E)) Unit V)
    (io : JIO Unit V) (s : S) (c : JChar)
    (h : IterYields ops s [ascii 0x5c, c]) :
    unescapeStringIO (E := E) ops cio io s [c] =
      printValues cio.prims io
        [printChar cio io (asciiLit 0x5c), printChar cio io c] := by
  rcases h with ⟨hf, first, hfirst, rest⟩
  rcases rest with ⟨last, hlast, hend⟩
  have hbound : ∃ fuel, ops.iterationBound s = fuel + 2 := by
    refine ⟨ops.iterationBound s - 2, ?_⟩
    simp only [List.length_cons, List.length_nil] at hf
    omega
  obtain ⟨fuel, hbound⟩ := hbound
  have hcontains : [c].contains c = true := by simp
  have hslash : (ascii 0x5c == asciiLit 0x5c) = true := rfl
  change ops.iterateAt s last = .ok none at hend
  simp only [unescapeStringIO, statefulOf, hfirst, hbound, ofString, pure_bind,
    unescapeLoop, popfirst, stringStep, hlast, hend, Stateful.peek, Option.map,
    Option.isSome, hslash, Bool.true_and, hcontains,
    ite_true, unescapeDiscardUnit]

private theorem smallHexValue (d : Nat) (h : d < 16) :
    hexValue (hexDigitChar d) = some d := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem smallHexChar (d : Nat) (h : d < 16) :
    JuliaLean.base.char.char_UInt32 d.toUInt32 = .ok (ascii d) := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem smallAsciiBytes (d : Nat) (h : d < 16) :
    charUtf8Bytes (ascii d) = [d.toUInt8] := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide


private theorem standardEscapeFacts {E : Type} (code value : Nat)
    (h : (code, value) ∈ [(0x61, 7), (0x62, 8), (0x74, 9), (0x6e, 10), (0x76, 11),
      (0x66, 12), (0x72, 13), (0x65, 27), (0x5c, 0x5c), (0x22, 0x22)]) :
    (ascii code == asciiLit 0x78 || ascii code == asciiLit 0x75 ||
      ascii code == asciiLit 0x55) = false ∧
    octalValue (ascii code) = none ∧
    (standardEscape (ascii code) : BufferShowM (StrIOError E) JChar) = pure (ascii value) ∧
    charUtf8Bytes (ascii value) = [value.toUInt8] := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem unescapeStandardBody {S R CU CT E V : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (cio : CharIO (BufferShowM (StrIOError E)) Unit V)
    (io : JIO Unit V) (s : S) (code value : Nat)
    (hc : (code, value) ∈ [(0x61, 7), (0x62, 8), (0x74, 9), (0x6e, 10), (0x76, 11),
      (0x66, 12), (0x72, 13), (0x65, 27), (0x5c, 0x5c), (0x22, 0x22)])
    (h : IterYields ops s [ascii 0x5c, ascii code]) :
    unescapeStringIO (E := E) ops cio io s [] = printChar cio io (ascii value) := by
  rcases h with ⟨hf, first, hfirst, rest⟩
  rcases rest with ⟨last, hlast, hend⟩
  have hbound : ∃ fuel, ops.iterationBound s = fuel + 2 := by
    refine ⟨ops.iterationBound s - 2, ?_⟩
    simp only [List.length_cons, List.length_nil] at hf
    omega
  obtain ⟨fuel, hbound⟩ := hbound
  obtain ⟨hkind, hoctal, hstandard, _⟩ := standardEscapeFacts (E := E) code value hc
  change ops.iterateAt s last = .ok none at hend
  have hslash : (ascii 0x5c == asciiLit 0x5c) = true := rfl
  simp only [unescapeStringIO, statefulOf, hfirst, hbound, ofString, pure_bind,
    unescapeLoop, popfirst, stringStep, hlast, hend, Stateful.peek, Option.map,
    Option.isSome, hslash, Bool.true_and, List.contains_nil, Bool.false_eq_true,
    hkind, hoctal, hstandard, if_true, if_false, unescapeDiscardUnit]

private theorem byteAsAscii {E V : Type}
    (cio : CharIO (BufferShowM (StrIOError E)) Unit V) (io : JIO Unit V)
    (d : Nat) (h : d < 16) :
    printChar cio io (ascii d) =
      (do let _ ← writeByteIO cio io d.toUInt8; pure ()) := by
  simp only [printChar, writeChar, smallAsciiBytes d h, List.forIn_cons, List.forIn_nil,
    bind_assoc, pure_bind, unescapeDiscardUnit]

private theorem unescapeHexByteBody {S R CU CT E V : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (cio : CharIO (BufferShowM (StrIOError E)) Unit V)
    (io : JIO Unit V) (s : S) (d : Nat) (hd : d < 16)
    (h : IterYields ops s [ascii 0x5c, ascii 0x78, hexDigitChar d]) :
    unescapeStringIO (E := E) ops cio io s [] = printChar cio io (ascii d) := by
  rcases h with ⟨hf, first, hfirst, rest⟩
  rcases rest with ⟨middle, hmiddle, rest⟩
  rcases rest with ⟨last, hlast, hend⟩
  have hbound : ∃ fuel, ops.iterationBound s = fuel + 3 := by
    refine ⟨ops.iterationBound s - 3, ?_⟩
    simp only [List.length_cons, List.length_nil] at hf
    omega
  obtain ⟨fuel, hbound⟩ := hbound
  change ops.iterateAt s last = .ok none at hend
  have hlarge : ¬ d > 0x10ffff := by omega
  have hslash : (ascii 0x5c == asciiLit 0x5c) = true := rfl
  have hx : (ascii 0x78 == asciiLit 0x78) = true := rfl
  rw [byteAsAscii cio io d hd]
  simp only [unescapeStringIO, statefulOf, hfirst, hbound, ofString, pure_bind,
    unescapeLoop, popfirst, stringStep, hmiddle, hlast, hend, Stateful.peek, Option.map,
    Option.isSome, hslash, hx, Bool.true_and, Bool.true_or, List.contains_nil,
    Bool.false_eq_true, Bool.true_eq, takeDigits, Option.bind,
    smallHexValue d hd, Nat.zero_mul, Nat.zero_add, hlarge, if_true, if_false,
    bind_assoc, unescapeDiscardUnit, Bool.false_or, decide_false, show ((1 : Nat) == 0) = false from rfl, show ((2 : Nat) == 2) = true from rfl]


private theorem unescapeHexUnicodeBody {S R CU CT E V : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (cio : CharIO (BufferShowM (StrIOError E)) Unit V)
    (io : JIO Unit V) (s : S) (kind d : Nat)
    (hk : kind = 0x75 ∨ kind = 0x55) (hd : d < 16)
    (h : IterYields ops s [ascii 0x5c, ascii kind, hexDigitChar d]) :
    unescapeStringIO (E := E) ops cio io s [] = printChar cio io (ascii d) := by
  rcases h with ⟨hf, first, hfirst, rest⟩
  rcases rest with ⟨middle, hmiddle, rest⟩
  rcases rest with ⟨last, hlast, hend⟩
  have hbound : ∃ fuel, ops.iterationBound s = fuel + 3 := by
    refine ⟨ops.iterationBound s - 3, ?_⟩
    simp only [List.length_cons, List.length_nil] at hf
    omega
  obtain ⟨fuel, hbound⟩ := hbound
  change ops.iterateAt s last = .ok none at hend
  have hlarge : ¬ d > 0x10ffff := by omega
  have hslash : (ascii 0x5c == asciiLit 0x5c) = true := rfl
  rcases hk with rfl | rfl <;>
    simp only [unescapeStringIO, statefulOf, hfirst, hbound, ofString, pure_bind,
      unescapeLoop, popfirst, stringStep, hmiddle, hlast, hend, Stateful.peek, Option.map,
      Option.isSome, hslash, Bool.true_and, Bool.true_or, Bool.false_or,
      List.contains_nil, Bool.false_eq_true, Bool.true_eq, takeDigits, Option.bind,
      smallHexValue d hd, Nat.zero_mul, Nat.zero_add, hlarge, if_true, if_false,
      smallHexChar d hd, ofChar, ofUnicode, JuliaLean.base.strings.unicode.liftChar,
      bind_assoc,
      show (ascii 0x75 == asciiLit 0x78) = false from rfl,
      show (ascii 0x75 == asciiLit 0x75) = true from rfl,
      show (ascii 0x55 == asciiLit 0x78) = false from rfl,
      show (ascii 0x55 == asciiLit 0x75) = false from rfl,
      show (ascii 0x55 == asciiLit 0x55) = true from rfl,
      show ((4 : Nat) == 2) = false from rfl,
      show ((8 : Nat) == 2) = false from rfl, unescapeDiscardUnit, Bool.false_or, decide_false, show ((1 : Nat) == 0) = false from rfl]

private theorem smallOctalValue (d : Nat) (h : d < 8) :
    (ascii (0x30 + d) == asciiLit 0x78 || ascii (0x30 + d) == asciiLit 0x75 ||
      ascii (0x30 + d) == asciiLit 0x55) = false ∧
    octalValue (ascii (0x30 + d)) = some d := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem unescapeOctalBody {S R CU CT E V : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (cio : CharIO (BufferShowM (StrIOError E)) Unit V)
    (io : JIO Unit V) (s : S) (d : Nat) (hd : d < 8)
    (h : IterYields ops s [ascii 0x5c, ascii (0x30 + d)]) :
    unescapeStringIO (E := E) ops cio io s [] = printChar cio io (ascii d) := by
  rcases h with ⟨hf, first, hfirst, rest⟩
  rcases rest with ⟨last, hlast, hend⟩
  have hbound : ∃ fuel, ops.iterationBound s = fuel + 2 := by
    refine ⟨ops.iterationBound s - 2, ?_⟩
    simp only [List.length_cons, List.length_nil] at hf
    omega
  obtain ⟨fuel, hbound⟩ := hbound
  change ops.iterateAt s last = .ok none at hend
  have hlarge : ¬ d > 255 := by omega
  have hslash : (ascii 0x5c == asciiLit 0x5c) = true := rfl
  obtain ⟨hkind, hoctal⟩ := smallOctalValue d hd
  rw [byteAsAscii cio io d (by omega)]
  simp only [unescapeStringIO, statefulOf, hfirst, hbound, ofString, pure_bind,
    unescapeLoop, popfirst, stringStep, hlast, hend, Stateful.peek, Option.map,
    Option.isSome, hslash, Bool.true_and, List.contains_nil, Bool.false_eq_true,
    hkind, hoctal, takeDigits, Option.bind, hlarge, if_true, if_false,
    bind_assoc, unescapeDiscardUnit]


private theorem unescapeSingletonLoop {E V : Type} (ds : JInt64 × JInt64) (c : JChar) :
    (forIn [c] PUnit.unit (characterPrintStep (E := E) (V := V) ds)) =
      printChar (bufferCharIO (E := E) (V := V) ds) (.plain ()) c := by
  simp only [List.forIn_cons, List.forIn_nil, characterPrintStep, bind_assoc,
    pure_bind, unescapeDiscardUnit]

private theorem unescapePairLoop {E V : Type} (ds : JInt64 × JInt64) (c : JChar) :
    printValues (bufferCharIO (E := E) (V := V) ds).prims (.plain ())
      [printChar (bufferCharIO (E := E) (V := V) ds) (.plain ()) (asciiLit 0x5c),
       printChar (bufferCharIO (E := E) (V := V) ds) (.plain ()) c] =
    forIn [ascii 0x5c, c] PUnit.unit (characterPrintStep (E := E) (V := V) ds) := by
  change lockedAll (bufferPrims ds) (.plain ()) _ = _
  rw [unescapeUnlocked]
  simp only [List.forIn_cons, List.forIn_nil, characterPrintStep, bind_assoc,
    pure_bind, unescapeDiscardUnit]
  rfl

private theorem unescapeCaptureNative {S R CU CT E V Ty : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (s : S) (hint : JInt64)
    (keep chars : List JChar)
    (hlast : ops.lastindex s = .ok hint) (hn : 0 ≤ hint.val)
    (hlen : (charBytes chars).length ≤ 2 ^ 40)
    (hbody : unescapeStringIO (E := E) ops (bufferCharIO (E := StrIOError E) (V := V) ds) (.plain ()) s keep =
      forIn chars PUnit.unit (characterPrintStep (E := StrIOError E) (V := V) ds)) :
    Unescapes ops ds a s keep (charBytes chars) := by
  refine ⟨⟨charBytes chars⟩, ?_, rfl⟩
  unfold unescapeString
  rw [hlast]
  change sprintIOBuffer (iobuffer.bitsConversions .i64) ds a .none hint
    (fun io (_ : Unit) => unescapeStringIO (E := E) ops (bufferCharIO ds) io s keep) () = _
  have hrun := characterSprintNative (E := StrIOError E) ds a hint chars hn hlen
  refine (sprintPlainAction ds a hint _ _ () ?_).trans hrun
  rw [hbody]

/-- Every branch of the full unescape contract; any nonnegative native hint is allocated. -/
theorem UnescapeOptions_proven : UnescapeOptions := by
  intro S R CU CT E V Ty ops ds a s hint hlast hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hi
    have hlen : (charBytes [ascii 0x5c, c]).length ≤ 2 ^ 40 := by
      have h := charOutputLength [ascii 0x5c, c]
      simp only [List.length_cons, List.length_nil] at h
      omega
    have hc := unescapeCaptureNative ops ds a s hint [c] [ascii 0x5c, c]
      hlast hn hlen (by
        rw [unescapeKeptBody ops (bufferCharIO ds) (.plain ()) s c hi]
        exact unescapePairLoop ds c)
    simpa only [charBytes, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil,
      show charUtf8Bytes (ascii 0x5c) = [0x5c] from rfl,
      List.cons_append, List.nil_append] using hc
  · intro code value hcode hi
    have hlen : (charBytes [ascii value]).length ≤ 2 ^ 40 := by
      have h := charOutputLength [ascii value]
      simp only [List.length_cons, List.length_nil] at h
      omega
    have hc := unescapeCaptureNative ops ds a s hint [] [ascii value]
      hlast hn hlen (by
        rw [unescapeStandardBody ops (bufferCharIO ds) (.plain ()) s code value hcode hi]
        exact (unescapeSingletonLoop ds (ascii value)).symm)
    have hbytes := (standardEscapeFacts (E := E) code value hcode).2.2.2
    simpa only [charBytes, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, hbytes] using hc
  · intro d hd hi
    have hlen : (charBytes [ascii d]).length ≤ 2 ^ 40 := by
      have h := charOutputLength [ascii d]
      simp only [List.length_cons, List.length_nil] at h
      omega
    have hc := unescapeCaptureNative ops ds a s hint [] [ascii d]
      hlast hn hlen (by
        rw [unescapeHexByteBody ops (bufferCharIO ds) (.plain ()) s d hd hi]
        exact (unescapeSingletonLoop ds (ascii d)).symm)
    simpa only [charBytes, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, smallAsciiBytes d hd] using hc
  · intro d hd hi
    have hlen : (charBytes [ascii d]).length ≤ 2 ^ 40 := by
      have h := charOutputLength [ascii d]
      simp only [List.length_cons, List.length_nil] at h
      omega
    have hc := unescapeCaptureNative ops ds a s hint [] [ascii d]
      hlast hn hlen (by
        rw [unescapeOctalBody ops (bufferCharIO ds) (.plain ()) s d hd hi]
        exact (unescapeSingletonLoop ds (ascii d)).symm)
    simpa only [charBytes, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, smallAsciiBytes d (by omega)] using hc
  · intro d hd hi
    have hlen : (charBytes [ascii d]).length ≤ 2 ^ 40 := by
      have h := charOutputLength [ascii d]
      simp only [List.length_cons, List.length_nil] at h
      omega
    have hc := unescapeCaptureNative ops ds a s hint [] [ascii d]
      hlast hn hlen (by
        rw [unescapeHexUnicodeBody ops (bufferCharIO ds) (.plain ()) s 0x75 d
          (Or.inl rfl) hd hi]
        exact (unescapeSingletonLoop ds (ascii d)).symm)
    simpa only [charBytes, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil] using hc
  · intro d hd hi
    have hlen : (charBytes [ascii d]).length ≤ 2 ^ 40 := by
      have h := charOutputLength [ascii d]
      simp only [List.length_cons, List.length_nil] at h
      omega
    have hc := unescapeCaptureNative ops ds a s hint [] [ascii d]
      hlast hn hlen (by
        rw [unescapeHexUnicodeBody ops (bufferCharIO ds) (.plain ()) s 0x55 d
          (Or.inr rfl) hd hi]
        exact (unescapeSingletonLoop ds (ascii d)).symm)
    simpa only [charBytes, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil] using hc

theorem UnescapeOptionsReasonable_proven : UnescapeOptionsReasonable :=
  UnescapeOptionsReasonable_weaken UnescapeOptions_proven

end JuliaLean.Proofs.base.strings.io

namespace JuliaLean.Proofs.base.strings.io

open JuliaLean JuliaLean.base JuliaLean.base.show JuliaLean.base.strings.io
open JuliaLean.Reasonable JuliaLean.Proofs.base.int

/-! ## Raw strings: reasonable tier -/

private def rawInserted (delim : JChar) : Nat → List JChar → Nat
  | pending, [] => pending
  | pending, c :: rest =>
    if c = ascii 0x5c then rawInserted delim (pending + 1) rest
    else if c = delim then pending + 1 + rawInserted delim 0 rest
    else rawInserted delim 0 rest

private theorem rawInsertedLength (delim : JChar) (pending : Nat) (cs : List JChar) :
    (rawEscapeChars delim pending cs).length = cs.length + rawInserted delim pending cs := by
  induction cs generalizing pending with
  | nil => simp only [rawEscapeChars, rawInserted, List.length_replicate, List.length_nil,
      Nat.zero_add]
  | cons c cs ih =>
    by_cases hb : c = ascii 0x5c
    · simp only [rawEscapeChars, rawInserted, hb, if_true, List.length_cons, ih]
      omega
    · by_cases hd : c = delim
      · subst c
        simp only [rawEscapeChars, rawInserted, hb, if_false, if_true,
          List.length_append, List.length_replicate, List.length_cons, ih]
        omega
      · simp only [rawEscapeChars, rawInserted, hb, hd, if_false,
          List.length_append, List.length_replicate, List.length_cons, ih]
        omega

private theorem rawInsertedBound (delim : JChar) (pending : Nat) (cs : List JChar) :
    rawInserted delim pending cs ≤ pending + cs.length := by
  induction cs generalizing pending with
  | nil => simp only [rawInserted, List.length_nil, Nat.add_zero]; exact Nat.le_refl _
  | cons c cs ih =>
    by_cases hb : c = ascii 0x5c
    · have h := ih (pending + 1)
      simp only [rawInserted, hb, if_true, List.length_cons]
      omega
    · by_cases hd : c = delim
      · subst c
        have h := ih 0
        simp only [rawInserted, hb, if_false, if_true, List.length_cons]
        omega
      · have h := ih 0
        simp only [rawInserted, hb, hd, if_false, List.length_cons]
        omega

private theorem rawAddedCount (delim : JChar) (cs : List JChar) :
    (rawEscapeChars delim 0 cs).length - cs.length = rawInserted delim 0 cs := by
  rw [rawInsertedLength]
  omega

private def rawWrites {m : Type → Type} [Monad m] {E V : Type}
    [MonadExceptOf ShowError m] [MonadExceptOf (StrIOError E) m]
    (cio : CharIO m Unit V) (io : JIO Unit V) : List JChar → m Unit
  | [] => pure ()
  | c :: cs => do printChar cio io c; rawWrites (E := E) cio io cs

private theorem rawWritesAppend {m : Type → Type} [Monad m] [LawfulMonad m] {E V : Type}
    [MonadExceptOf ShowError m] [MonadExceptOf (StrIOError E) m]
    (cio : CharIO m Unit V) (io : JIO Unit V) (xs ys : List JChar) :
    rawWrites (E := E) cio io (xs ++ ys) =
      (do rawWrites (E := E) cio io xs; rawWrites (E := E) cio io ys) := by
  induction xs with
  | nil => simp only [List.nil_append, rawWrites, pure_bind]
  | cons x xs ih => simp only [List.cons_append, rawWrites, ih, bind_assoc]

private def rawWriteStep {m : Type → Type} [Monad m] {E V : Type}
    [MonadExceptOf ShowError m] [MonadExceptOf (StrIOError E) m]
    (cio : CharIO m Unit V) (io : JIO Unit V) (c : JChar) (_ : PUnit) : m (ForInStep PUnit) := do
  printChar cio io c
  pure (.yield PUnit.unit)

private theorem rawWritesForIn {m : Type → Type} [Monad m] [LawfulMonad m] {E V : Type}
    [MonadExceptOf ShowError m] [MonadExceptOf (StrIOError E) m]
    (cio : CharIO m Unit V) (io : JIO Unit V) (cs : List JChar) :
    forIn cs PUnit.unit (rawWriteStep (E := E) cio io) = rawWrites (E := E) cio io cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.forIn_cons, rawWriteStep, bind_assoc, pure_bind, ih, rawWrites]

private theorem rawRepeatWrites {m : Type → Type} [Monad m] [LawfulMonad m] {E V : Type}
    [MonadExceptOf ShowError m] [MonadExceptOf (StrIOError E) m]
    (cio : CharIO m Unit V) (io : JIO Unit V) (xs : List Nat) :
    (do for _ in xs do let _ ← writeChar cio io (asciiLit 0x5c)) =
      rawWrites (E := E) cio io (List.replicate xs.length (ascii 0x5c)) := by
  induction xs with
  | nil => simp only [List.forIn_nil, List.length_nil, List.replicate_zero, rawWrites, pure_bind]
  | cons x xs ih =>
    simp only [List.forIn_cons, List.length_cons, List.replicate_succ, rawWrites,
      printChar, bind_assoc, pure_bind, ih, ascii]
    rfl


private theorem rawFoldList {m : Type → Type} [Monad m] [LawfulMonad m]
    {S R CU CT E β : Type} [MonadExceptOf (StrIOError E) m]
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E) (s : S)
    (body : JChar → β → m (ForInStep β)) (cs : List JChar)
    (fuel : Nat) (next : Option (JChar × Index)) (initial : β)
    (hf : cs.length ≤ fuel) (hn : StringOutput.Pending ops s next cs) :
    foldCharsLoop ops s body fuel next initial = forIn cs initial body := by
  induction cs generalizing fuel next initial with
  | nil =>
    cases next with
    | none => simp only [foldCharsLoop, List.forIn_nil]
    | some pair => exact False.elim hn
  | cons c cs ih =>
    cases next with
    | none => exact False.elim hn
    | some pair =>
      rcases pair with ⟨d, i⟩
      obtain ⟨hcd, ht⟩ := hn
      subst d
      cases fuel with
      | zero => simp only [List.length_cons] at hf; omega
      | succ fuel =>
        have hf' : cs.length ≤ fuel := by simp only [List.length_cons] at hf; omega
        simp only [foldCharsLoop, List.forIn_cons]
        apply congrArg (fun continuation => body c initial >>= continuation)
        funext step
        cases step with
        | done final => rfl
        | yield final =>
          cases cs with
          | nil =>
            change ops.iterateAt s i = .ok none at ht
            simp only [ht, ofString, pure_bind, foldCharsLoop, List.forIn_nil]
          | cons d ds =>
            obtain ⟨j, hj, hrest⟩ := ht
            simp only [hj, ofString, pure_bind]
            exact ih fuel (some (d, j)) final hf' ⟨rfl, hrest⟩

private theorem rawFoldYields {m : Type → Type} [Monad m] [LawfulMonad m]
    {S R CU CT E β : Type} [MonadExceptOf (StrIOError E) m]
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E) (s : S)
    (body : JChar → β → m (ForInStep β)) (cs : List JChar) (initial : β)
    (h : IterYields ops s cs) :
    foldChars ops s initial body = forIn cs initial body := by
  rcases h with ⟨hf, hi⟩
  cases cs with
  | nil => simp only [foldChars, hi, ofString, pure_bind, foldCharsLoop, List.forIn_nil]
  | cons c cs =>
    obtain ⟨i, hi, ht⟩ := hi
    simp only [foldChars, hi, ofString, pure_bind]
    exact rawFoldList ops s body (c :: cs) (ops.iterationBound s) (some (c, i)) initial
      hf ⟨rfl, ht⟩


private def rawStep {m : Type → Type} [Monad m] {E V : Type}
    [MonadExceptOf ShowError m] [MonadExceptOf (StrIOError E) m]
    (cio : CharIO m Unit V) (io : JIO Unit V) (delim c : JChar)
    (state : Nat × JInt64) : m (ForInStep (Nat × JInt64)) := do
  let (pending, total) := state
  let next ← if c == asciiLit 0x5c then pure (pending + 1, total)
    else if c == delim then do
      for _ in List.range (pending + 1) do let _ ← writeChar cio io (asciiLit 0x5c)
      pure (0, int.add total (int.lit .i64 (pending + 1)))
    else pure (0, total)
  let _ ← writeChar cio io c
  pure (.yield next)

private def rawFinish {m : Type → Type} [Monad m] {E V : Type}
    [MonadExceptOf ShowError m] [MonadExceptOf (StrIOError E) m]
    (cio : CharIO m Unit V) (io : JIO Unit V) (state : Nat × JInt64) : m JInt64 := do
  for _ in List.range state.1 do let _ ← writeChar cio io (asciiLit 0x5c)
  pure (int.add state.2 (int.lit .i64 state.1))

private theorem rawCountAdd (total : Int) (n : Nat) :
    int.add (iobuffer.i total) (int.lit .i64 n) = iobuffer.i (total + n) :=
  addCount total n

private theorem rawCountAddSucc (total : Int) (n : Nat) :
    int.add (iobuffer.i total) (int.lit .i64 ((n : Int) + 1)) =
      iobuffer.i (total + ((n : Int) + 1)) :=
  addCount total ((n : Int) + 1)

private theorem rawStepDelim {m : Type → Type} [Monad m] [LawfulMonad m] {E V : Type}
    [MonadExceptOf ShowError m] [MonadExceptOf (StrIOError E) m]
    (cio : CharIO m Unit V) (io : JIO Unit V) (delim c : JChar) (pending : Nat)
    (total : JInt64) (hback : (c == asciiLit 0x5c) = false) (hdelim : (c == delim) = true) :
    rawStep (E := E) cio io delim c (pending, total) =
      (do
        rawWrites (E := E) cio io (List.replicate (pending + 1) (ascii 0x5c))
        printChar cio io c
        pure (.yield (0, int.add total (int.lit .i64 (pending + 1))))) := by
  have hrepeat := rawRepeatWrites (E := E) cio io (List.range (pending + 1))
  rw [List.length_range] at hrepeat
  rw [← hrepeat]
  simp only [rawStep, hback, hdelim, Bool.false_eq_true, if_false, if_true, printChar,
    bind_assoc, pure_bind]

private theorem rawEscapeDelim (delim c : JChar) (pending : Nat) (cs : List JChar)
    (hb : ¬ c = ascii 0x5c) (hd : c = delim) :
    rawEscapeChars delim pending (c :: cs) =
      List.replicate (pending + 1) (ascii 0x5c) ++ c :: rawEscapeChars delim 0 cs := by
  simp only [rawEscapeChars, if_neg hb, if_pos hd]

private theorem rawInsertedDelim (delim c : JChar) (pending : Nat) (cs : List JChar)
    (hb : ¬ c = ascii 0x5c) (hd : c = delim) :
    rawInserted delim pending (c :: cs) = pending + 1 + rawInserted delim 0 cs := by
  simp only [rawInserted, if_neg hb, if_pos hd]

private theorem rawForInFinish {m : Type → Type} [Monad m] [LawfulMonad m] {E V : Type}
    [MonadExceptOf ShowError m] [MonadExceptOf (StrIOError E) m]
    (cio : CharIO m Unit V) (io : JIO Unit V) (delim : JChar)
    (cs : List JChar) (pending : Nat) (total : Int) :
    (do
      let state ← forIn cs (pending, iobuffer.i total) (rawStep (E := E) cio io delim)
      rawFinish (E := E) cio io state) =
    (do
      rawWrites (E := E) cio io (rawEscapeChars delim pending cs)
      pure (iobuffer.i (total + rawInserted delim pending cs))) := by
  induction cs generalizing pending total with
  | nil =>
    simp only [List.forIn_nil, pure_bind, rawFinish, rawRepeatWrites,
      List.length_range, rawCountAdd, rawEscapeChars, rawInserted]
    have hrepeat := rawRepeatWrites (E := E) cio io (List.range pending)
    simp only [List.length_range] at hrepeat
    simpa only [bind_assoc, pure_bind] using
      congrArg (fun action : m Unit => action >>= fun _ => pure (iobuffer.i (total + pending))) hrepeat
  | cons c cs ih =>
    by_cases hb : c = ascii 0x5c
    · have hback : (c == asciiLit 0x5c) = true := by
        change (c == ascii 0x5c) = true
        simp [hb]
      simp only [List.forIn_cons, rawStep, hback, if_true, pure_bind, bind_assoc]
      rw [ih (pending + 1) total]
      simp only [rawEscapeChars, rawInserted, hb, if_true, rawWrites, printChar,
        bind_assoc, pure_bind]
    · have hback : (c == asciiLit 0x5c) = false := by
        change (c == ascii 0x5c) = false
        simp [hb]
      by_cases hd : c = delim
      · have hdelim : (c == delim) = true := by simp [hd]
        simp only [List.forIn_cons]
        rw [rawStepDelim (E := E) cio io delim c pending (iobuffer.i total) hback hdelim]
        simp only [bind_assoc, pure_bind, rawCountAddSucc]
        simp only [ih 0 (total + ((pending : Int) + 1))]
        rw [rawEscapeDelim delim c pending cs hb hd, rawInsertedDelim delim c pending cs hb hd]
        have hcount : total + ((pending : Int) + 1) + ((rawInserted delim 0 cs : Nat) : Int) =
            total + ((pending + 1 + rawInserted delim 0 cs : Nat) : Int) := by
          omega
        rw [hcount]
        simp only [rawWritesAppend, rawWrites, printChar, bind_assoc, pure_bind]
      · have hdelim : (c == delim) = false := by simp [hd]
        simp only [List.forIn_cons, rawStep, hback, hdelim, Bool.false_eq_true, if_false, pure_bind, bind_assoc]
        simp only [← bind_assoc, ih 0 total, bind_assoc]
        simp only [rawEscapeChars, rawInserted, hb, hd, if_false,
          List.replicate_zero, List.nil_append, rawWrites, printChar, bind_assoc, pure_bind]

private theorem rawBodyYields {m : Type → Type} [Monad m] [LawfulMonad m]
    {S R CU CT E V : Type} [MonadExceptOf ShowError m] [MonadExceptOf (StrIOError E) m]
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (cio : CharIO m Unit V) (io : JIO Unit V) (s : S) (cs : List JChar) (delim : JChar)
    (h : IterYields ops s cs) :
    escapeRawStringIO (E := E) ops cio io s delim =
      (do
        rawWrites (E := E) cio io (rawEscapeChars delim 0 cs)
        pure (iobuffer.i (rawInserted delim 0 cs))) := by
  change (do
    let state ← foldChars ops s (0, iobuffer.i 0) (rawStep (E := E) cio io delim)
    rawFinish (E := E) cio io state) = _
  rw [rawFoldYields ops s (rawStep (E := E) cio io delim) cs (0, iobuffer.i 0) h]
  simpa only [Int.zero_add] using rawForInFinish (E := E) cio io delim cs 0 0


private theorem rawWritesRecording {E V : Type} (ds : JInt64 × JInt64)
    (cs : List JChar) (r : Rec) :
    rawWrites (E := E) (recCharIO (E := E) (V := V) ds) (.plain ()) cs r =
      .ok () { r with bytes := r.bytes ++ charBytes cs } := by
  induction cs generalizing r with
  | nil => simp only [rawWrites, charBytes, List.map_nil, List.flatten_nil,
      List.append_nil, Pure.pure, EStateM.pure]
  | cons c cs ih =>
    simp only [rawWrites, Bind.bind, EStateM.bind, StringOutput.printCharRun, ih,
      charBytes, List.map_cons, List.flatten_cons, List.append_assoc]

private theorem rawPureForIn {α β E : Type} (xs : List α) (initial : β) (f : α → β → β) :
    (forIn xs initial (fun x state => .ok (.yield (f x state))) : Except E β) =
      .ok (xs.foldl (fun state x => f x state) initial) := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind, Except.bind, List.foldl_cons, ih]

private theorem rawDevnullChar {E V : Type} (ds : JInt64 × JInt64) (c : JChar) :
    printChar (devnullCharIO (E := StrIOError E) (V := V) ds) (.plain ()) c =
      (.ok () : Except (Error (StrIOError E)) Unit) := by
  simp only [printChar, writeChar, writeByteIO, devnullCharIO, Bind.bind,
    Except.bind, Pure.pure, Except.pure, rawPureForIn]

private theorem rawWritesDevnull {E V : Type} (ds : JInt64 × JInt64) (cs : List JChar) :
    rawWrites (E := E) (devnullCharIO (E := StrIOError E) (V := V) ds) (.plain ()) cs =
      (.ok () : Except (Error (StrIOError E)) Unit) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [rawWrites, rawDevnullChar, Bind.bind, Except.bind, ih]

private theorem rawDevnull {S R CU CT E V : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (s : S) (cs : List JChar) (delim : JChar)
    (h : IterYields ops s cs) :
    escapeRawStringIO (E := E) ops (devnullCharIO (E := StrIOError E) (V := V) ds)
      (.plain ()) s delim = .ok (iobuffer.i (rawInserted delim 0 cs)) := by
  rw [rawBodyYields ops (devnullCharIO ds) (.plain ()) s cs delim h]
  simp only [rawWritesDevnull, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem rawWritesBuffer {E V : Type} (ds : JInt64 × JInt64) (cs : List JChar) :
    rawWrites (E := E) (bufferCharIO (E := StrIOError E) (V := V) ds) (.plain ()) cs =
      forIn cs PUnit.unit (characterPrintStep (E := StrIOError E) (V := V) ds) :=
  (rawWritesForIn (E := E) (bufferCharIO ds) (.plain ()) cs).symm

private theorem rawSprint {S R CU CT E V Ty : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (s : S) (cs : List JChar)
    (delim : JChar) (hint : JInt64) (hn : 0 ≤ hint.val)
    (hlen : (charBytes (rawEscapeChars delim 0 cs)).length ≤ 2 ^ 40)
    (h : IterYields ops s cs) :
    sprintIOBuffer (iobuffer.bitsConversions .i64) ds a .none hint
      (fun io (_ : Unit) => escapeRawStringIO (E := E) ops (bufferCharIO (E := StrIOError E) ds) io s delim) () =
      .ok ⟨charBytes (rawEscapeChars delim 0 cs)⟩ := by
  have hbody := rawBodyYields ops
    (bufferCharIO (E := StrIOError E) (V := V) ds) (.plain ()) s cs delim h
  rw [rawWritesBuffer] at hbody
  have hfinish :
      (do
        let _ ← escapeRawStringIO (E := E) ops (bufferCharIO (E := StrIOError E) (V := V) ds) (.plain ()) s delim
        liftBuffer iobuffer.takestring : BufferShowM (StrIOError E) (List UInt8)) =
      (do
        let _ ← forIn (rawEscapeChars delim 0 cs) PUnit.unit
          (characterPrintStep (E := StrIOError E) (V := V) ds)
        liftBuffer iobuffer.takestring) := by
    rw [hbody]
    simp only [bind_assoc, pure_bind]
  have hrun := characterSprintNative (E := StrIOError E) ds a hint
    (rawEscapeChars delim 0 cs) hn hlen
  exact (sprintPlainAction ds a hint _ _ () hfinish).trans hrun
private theorem rawReasonableHint (hint : JInt64)
    (hr : ReasonableJInt hint) (hn : 0 ≤ hint.val) : hint.val ≤ 2 ^ 31 := by
  rcases hint with ⟨value, hvalid⟩
  cases value with
  | ofNat n =>
    change n ≤ 2 ^ 31 at hr
    change (n : Int) ≤ 2 ^ 31
    omega
  | negSucc n =>
    change 0 ≤ Int.negSucc n at hn
    omega

private theorem escapeRawStringWithCount {S R CU CT E V Ty : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (s : S) (delim : JChar) (count : JInt64)
    (h : escapeRawStringIO (E := E) ops (devnullCharIO (E := StrIOError E) (V := V) ds)
      (.plain ()) s delim = .ok count) :
    escapeRawString ops ds a s delim =
      (if count.val == 0 then .ok (.original s) else do
        let out ← sprintIOBuffer (iobuffer.bitsConversions .i64) ds a .none
          (int.add (JuliaLean.base.strings.basic.sizeofString ops s) count)
          (fun io (_ : Unit) => escapeRawStringIO (E := E) ops (bufferCharIO ds) io s delim) ()
        pure (.copied out.bytes)) := by
  simp only [escapeRawString, h, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Rewriting with this equation replaces a kernel unfolding of `iobuffer.i`. -/
private theorem rawIWrap (x : Int) : iobuffer.i x = JInt.wrap .i64 x := rfl

private theorem rawRecordingClause {S R CU CT E V : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (s : S) (cs : List JChar) (delim : JChar) (r : Rec)
    (hi : IterYields ops s cs) :
    escapeRawStringIO ops (recCharIO (E := E) (V := V) ds) (.plain ()) s delim r =
      .ok (JInt.wrap .i64 (rawInserted delim 0 cs))
        { r with bytes := r.bytes ++ charBytes (rawEscapeChars delim 0 cs) } := by
  rw [rawBodyYields ops (recCharIO (E := E) (V := V) ds) (.plain ()) s cs delim hi,
    ← rawIWrap]
  simp only [Bind.bind, EStateM.bind, rawWritesRecording, Pure.pure, EStateM.pure]

private theorem rawZeroCount (delim : JChar) (cs : List JChar)
    (hz : rawInserted delim 0 cs = 0) :
    ((iobuffer.i (rawInserted delim 0 cs)).val == 0) = true := by
  have hval : (iobuffer.i (rawInserted delim 0 cs)).val = (rawInserted delim 0 cs : Int) :=
    appendLit (by omega)
  rw [hval, hz] <;> exact rfl

private theorem rawZeroClause {S R CU CT E V Ty : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (s : S) (cs : List JChar) (delim : JChar)
    (hi : IterYields ops s cs) (hz : rawInserted delim 0 cs = 0) :
    escapeRawString ops ds a s delim = .ok (RawStringResult.original s) := by
  rw [escapeRawStringWithCount ops ds a s delim _ (rawDevnull (V := V) ops ds s cs delim hi),
    if_pos (rawZeroCount delim cs hz)]

private theorem rawHintValue {S R CU CT E : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E) (s : S) (n : Nat)
    (hsize : 0 ≤ (JuliaLean.base.strings.basic.sizeofString ops s).val)
    (hbound : (JuliaLean.base.strings.basic.sizeofString ops s).val ≤ 2 ^ 31)
    (hn : n ≤ 2 ^ 32) :
    (int.add (JuliaLean.base.strings.basic.sizeofString ops s) (iobuffer.i n)).val =
      (JuliaLean.base.strings.basic.sizeofString ops s).val + n := by
  have hs : JuliaLean.base.strings.basic.sizeofString ops s =
      iobuffer.i (JuliaLean.base.strings.basic.sizeofString ops s).val := by
    apply Subtype.ext
    rw [rawIWrap]
    exact (wrapInt_of_inRange .i64 _
      (JuliaLean.base.strings.basic.sizeofString ops s).property).symm
  have hh : int.add (JuliaLean.base.strings.basic.sizeofString ops s) (iobuffer.i n) =
      iobuffer.i ((JuliaLean.base.strings.basic.sizeofString ops s).val + n) := by
    calc
      int.add (JuliaLean.base.strings.basic.sizeofString ops s) (iobuffer.i n) =
          int.add (iobuffer.i (JuliaLean.base.strings.basic.sizeofString ops s).val)
            (iobuffer.i n) :=
        congrArg (fun value => int.add value (iobuffer.i n)) hs
      _ = iobuffer.i ((JuliaLean.base.strings.basic.sizeofString ops s).val + n) := by
        simp only [rawIWrap]
        exact addCount _ _
  rw [hh]
  exact appendLit (by omega)

private theorem rawPositiveClause {S R CU CT E V Ty : Type}
    (ops : JuliaLean.base.strings.basic.StringOps S R JChar CU CT E)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (s : S) (cs : List JChar) (delim : JChar)
    (hi : IterYields ops s cs) (hcs : cs.length ≤ 2 ^ 31)
    (hstring : reasonableStringInput ops s) (hpositive : 0 < rawInserted delim 0 cs)
    (hsize : 0 ≤ (JuliaLean.base.strings.basic.sizeofString ops s).val) :
    escapeRawString ops ds a s delim =
      .ok (RawStringResult.copied (charBytes (rawEscapeChars delim 0 cs))) := by
  have hinserted := rawInsertedBound delim 0 cs
  have hsizeBound : (JuliaLean.base.strings.basic.sizeofString ops s).val ≤ 2 ^ 31 :=
    rawReasonableHint _ hstring.2.2.2.1 hsize
  have hhint := rawHintValue ops s (rawInserted delim 0 cs) hsize hsizeBound (by omega)
  have hnonnegative : 0 ≤ (int.add (JuliaLean.base.strings.basic.sizeofString ops s)
      (iobuffer.i (rawInserted delim 0 cs))).val := by
    rw [hhint]
    omega
  have hbytes : (charBytes (rawEscapeChars delim 0 cs)).length ≤ 2 ^ 40 := by
    have h := charOutputLength (rawEscapeChars delim 0 cs)
    have hlength := rawInsertedLength delim 0 cs
    omega
  have hrun := rawSprint ops ds a s cs delim
    (int.add (JuliaLean.base.strings.basic.sizeofString ops s)
      (iobuffer.i (rawInserted delim 0 cs))) hnonnegative hbytes hi
  have hival : (iobuffer.i (rawInserted delim 0 cs)).val = (rawInserted delim 0 cs : Int) :=
    appendLit (by omega)
  have hnzero : ((iobuffer.i (rawInserted delim 0 cs)).val == 0) = false := by
    rw [hival]
    have hz : (rawInserted delim 0 cs : Int) ≠ 0 := by omega
    exact beq_false_of_ne hz
  have hcond : ¬ (((iobuffer.i (rawInserted delim 0 cs)).val == 0) = true) :=
    fun h => Bool.false_ne_true (hnzero.symm.trans h)
  rw [escapeRawStringWithCount ops ds a s delim _ (rawDevnull (V := V) ops ds s cs delim hi),
    if_neg hcond, hrun] <;> rfl

/-- The reasonable tier keeps every pending count and allocation hint in native range. -/
theorem RawStringSpecReasonable_proven : RawStringSpecReasonable := by
  intro S R CU CT E V Ty ops ds a s cs delim r _ _ hcs _ _ hstring hi
  change cs.length ≤ 2 ^ 31 at hcs
  dsimp only
  have hcount : (rawEscapeChars delim 0 cs).length - cs.length = rawInserted delim 0 cs :=
    rawAddedCount delim cs
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [hcount]
    exact rawRecordingClause ops ds s cs delim r hi
  · intro hz
    rw [hcount] at hz
    exact rawZeroClause ops ds a s cs delim hi hz
  · intro hpositive hsize
    rw [hcount] at hpositive
    exact rawPositiveClause ops ds a s cs delim hi hcs hstring hpositive hsize

private def rawCounterIndex (remaining : Nat) : JInt64 :=
  iobuffer.i (9223372036854775807 - (remaining : Int))

private theorem rawCounterIndexValue (remaining : Nat)
    (fits : remaining ≤ 18446744073709551615) :
    (rawCounterIndex remaining).val = 9223372036854775807 - (remaining : Int) :=
  appendLit (by omega)

private def rawCounterOps :=
  { packedSingletonOps with
    iterationBound := fun _ => 18446744073709551616
    iterateFirst := fun _ => .ok (some (ascii 0x22, rawCounterIndex 18446744073709551615))
    iterateAt := fun _ index =>
      if index.val = 9223372036854775807 then .ok none
      else .ok (some (ascii 0x22, iobuffer.i (index.val + 1))) }

private theorem rawCounterIterates (remaining : Nat) (fits : remaining ≤ 18446744073709551615) :
    IterFrom rawCounterOps packedSingletonSource (rawCounterIndex remaining)
      (List.replicate remaining (ascii 0x22)) := by
  induction remaining with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    refine ⟨rawCounterIndex n, ?_, ih (by omega)⟩
    have advance : 9223372036854775807 - ((n + 1 : Nat) : Int) + 1 =
        9223372036854775807 - (n : Int) := by omega
    have unequal : 9223372036854775807 - ((n + 1 : Nat) : Int) ≠ 9223372036854775807 := by
      omega
    simp only [rawCounterOps]
    rw [rawCounterIndexValue _ fits, if_neg unequal, advance]
    rfl

private theorem rawCounterYield :
    IterYields rawCounterOps packedSingletonSource
      (List.replicate 18446744073709551616 (ascii 0x22)) := by
  refine ⟨?_, ?_⟩
  · rw [List.length_replicate]
    decide
  · rw [show (18446744073709551616 : Nat) = 18446744073709551615 + 1 by decide,
      List.replicate_succ]
    exact ⟨_, rfl, rawCounterIterates _ (by decide)⟩

private theorem rawInsertedQuotes (n : Nat) :
    rawInserted (ascii 0x22) 0 (List.replicate n (ascii 0x22)) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, rawInsertedDelim _ _ _ _ (by decide) rfl, ih]
    omega

/-- The full contract permits a synthetic iterator with one more item than
fits in an unsigned native length. Its positive count wraps to zero. -/
theorem rawStringUnrestrictedCount : ¬ RawStringSpec := by
  intro spec
  let chars := List.replicate 18446744073709551616 (ascii 0x22)
  have ran := rawDevnull (V := Unit) rawCounterOps openBatchDims packedSingletonSource
    chars (ascii 0x22) rawCounterYield
  have wrapped : ((iobuffer.i (rawInserted (ascii 0x22) 0 chars)).val == 0) = true := by
    rw [show rawInserted (ascii 0x22) 0 chars = 18446744073709551616 from rawInsertedQuotes _]
    decide
  have returned : escapeRawString rawCounterOps openBatchDims openBatchContext packedSingletonSource
      (ascii 0x22) = .ok (.original packedSingletonSource) := by
    rw [escapeRawStringWithCount _ _ _ _ _ _ ran, if_pos wrapped]
  have promised := (spec rawCounterOps openBatchDims openBatchContext packedSingletonSource
    chars (ascii 0x22) ⟨[], 0⟩ rawCounterYield).2.2.1
      (by rw [rawAddedCount, rawInsertedQuotes]; decide) (by decide)
  rw [returned] at promised
  cases promised

/-- A nonnegative size hint does not interfere with propagating a callback error. -/
theorem sprintCallbackError {E V Ty R : Type} (ds : JInt64 × JInt64)
    (a : AnyOps V Ty) (error : E) (hint : JInt64) (hn : 0 ≤ hint.val) :
    sprintIOBuffer (iobuffer.bitsConversions .i64) ds a .none hint
      (fun (_ : JIO Unit V) (_ : Unit) => (throwCallback error : BufferShowM E R)) () =
      .error (.callback error) := by
  simp only [sprintIOBuffer, characterInitialBufferNative hint hn, Except.mapError,
    Bind.bind, Except.bind, sprintContext, Pure.pure, EStateM.pure, EStateM.bind,
    throwCallback, MonadExceptOf.throw] <;> rfl

private theorem zeroCountWrite (bytes : List UInt8)
    (wrapped : iobuffer.u bytes.length = iobuffer.u 0) :
    iobuffer.unsafeWrite bytes (appendState [] 0) = .ok (iobuffer.i 0) (appendState [] 0) := by
  have room : iobuffer.ensureroom (iobuffer.u 0) (appendState [] 0) =
      .ok () (appendState [] 0) := rfl
  have wr : iobuffer.writeAt true [] (iobuffer.i 1) (bytes.take 0) = .ok [] := by
    rw [List.take_zero]
    rfl
  simp only [iobuffer.unsafeWrite, wrapped, Bind.bind, EStateM.bind, room,
    get, getThe, MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure]
  change (match iobuffer.writeAt true [] (iobuffer.i 1) (bytes.take 0) with
    | .ok _ => EStateM.Result.ok (iobuffer.i 0) (appendState [] 0)
    | .error error => EStateM.Result.error error (appendState [] 0)) = _
  rw [wr]

private theorem initialZeroBuffer :
    newBufferState (iobuffer.bitsConversions .i64) (some (iobuffer.i 0)) =
      .ok (appendState [] 0) := by
  simpa only [appendZeroVal, Int.toNat_zero, List.replicate_zero] using
    characterInitialBufferNative (iobuffer.i 0) (by decide)

private theorem bufferBytesPlain {E V : Type} (ds : JInt64 × JInt64) (bytes : List UInt8) :
    bufferBytes (E := E) ds bytes (.plain () : JIO Unit V) =
      (writeBufferBytes (.plain () : JIO Unit V) bytes >>= fun _ => pure ()) := rfl

private theorem writeBufferBytesPlain {E V : Type} (bytes : List UInt8) :
    writeBufferBytes (E := E) (.plain () : JIO Unit V) bytes =
      liftBuffer (iobuffer.unsafeWrite bytes) := rfl

private theorem discardBufferCount {E : Type} (write : iobuffer.M JInt64)
    (before after : iobuffer.BufferState) (count : JInt64)
    (written : write before = .ok count after) :
    (liftBuffer (E := E) write >>= fun _ => pure ()) before = .ok () after := by
  simp only [Bind.bind, EStateM.bind, liftBuffer, written, Pure.pure, EStateM.pure]

private theorem printZeroWrappedWrite (bytes : List UInt8)
    (wrapped : iobuffer.u bytes.length = iobuffer.u 0) :
    bufferBytes (E := Empty) (V := Unit) (iobuffer.i 0, iobuffer.i 0)
      bytes (.plain ()) (appendState [] 0) = .ok () (appendState [] 0) := by
  rw [bufferBytesPlain, writeBufferBytesPlain]
  exact discardBufferCount (E := Empty) (iobuffer.unsafeWrite bytes)
    (appendState [] 0) (appendState [] 0) (iobuffer.i 0) (zeroCountWrite bytes wrapped)

private theorem takeZeroBuffer :
    iobuffer.takestring (appendState [] 0) = .ok [] (iobuffer.resetTaken (appendState [] 0)) := rfl

private theorem reprZeroWrappedWrite (bytes : List UInt8)
    (wrapped : iobuffer.u bytes.length = iobuffer.u 0) :
    reprIOBuffer (E := Empty) (iobuffer.i 0, iobuffer.i 0) OpenBatch.unusedContextOps .none
      (fun io (_ : Unit) => bufferBytes (iobuffer.i 0, iobuffer.i 0) bytes io) () = .ok ⟨[]⟩ :=
  OpenBatch.stagedSprintNone _ _ _ _ _ () _ _ _ () []
    initialZeroBuffer (printZeroWrappedWrite bytes wrapped) takeZeroBuffer

private theorem sprintZeroPayload :
    ∃ bytes : List UInt8, bytes ≠ [] ∧ iobuffer.u bytes.length = iobuffer.u 0 := by
  let bytes := List.replicate 18446744073709551616 (0x61 : UInt8)
  have count : bytes.length = 18446744073709551616 := by
    simp only [bytes, List.length_replicate]
  refine ⟨bytes, ?_, ?_⟩
  · intro empty
    rw [empty] at count
    change 0 = 18446744073709551616 at count
    omega
  · rw [count]
    apply Subtype.ext
    change (18446744073709551616 : Int) % 18446744073709551616 = 0
    exact Int.emod_self

private def buildingPayload (tail : List UInt8) : List UInt8 :=
  List.replicate 16 0x61 ++ tail

private theorem buildingPayloadWrite (tail : List UInt8)
    (hlen : (buildingPayload tail).length = 2 ^ 63) (capacity : Nat)
    (hc : capacity = 8 ∨ capacity = 16) :
    iobuffer.unsafeWrite (buildingPayload tail)
      (appendState (List.replicate capacity 0) 0) =
    .ok (iobuffer.i capacity) (appendState (List.replicate capacity 0x61) capacity) := by
  have htake8 : (buildingPayload tail).take 8 = List.replicate 8 0x61 := rfl
  have htake16 : (buildingPayload tail).take 16 = List.replicate 16 0x61 := rfl
  unfold iobuffer.unsafeWrite
  rw [hlen]
  rcases hc with rfl | rfl
  · change (match iobuffer.writeAt true (List.replicate 8 0) (iobuffer.i 1)
          ((buildingPayload tail).take 8) with
        | .error e => EStateM.Result.error e (appendState (List.replicate 8 0) 0)
        | .ok data => EStateM.Result.ok (iobuffer.i 8) (appendState data 8)) = _
    rw [htake8]
    rfl
  · change (match iobuffer.writeAt true (List.replicate 16 0) (iobuffer.i 1)
          ((buildingPayload tail).take 16) with
        | .error e => EStateM.Result.error e (appendState (List.replicate 16 0) 0)
        | .ok data => EStateM.Result.ok (iobuffer.i 16) (appendState data 16)) = _
    rw [htake16]
    rfl

private def buildingPrinter (bytes : List UInt8) : StrArg Empty Unit :=
  .other (bufferBytes (iobuffer.i 0, iobuffer.i 0) bytes)

private def buildingRun (xs : List (StrArg Empty Unit)) :=
  printToString JuliaLean.Proofs.base.intfuncs.exactDigitCallees
    (iobuffer.i 0, iobuffer.i 0) OpenBatch.unusedContextOps xs

private def buildingCapture (run : EStateM.Result (Error Empty) iobuffer.BufferState Unit) :
    Except (Error Empty) JuliaString :=
  match run with
  | .ok () state =>
    match iobuffer.takestring state with
    | .ok bytes _ => .ok ⟨bytes⟩
    | .error e _ => .error (.buffer e)
  | .error e _ => .error e

private theorem buildingSingleAction (f : JIO Unit Unit → BufferShowM Empty Unit) :
    buildingRun [.other f] =
      buildingCapture (f (.plain ()) (appendState (List.replicate 8 0) 0)) := by
  unfold buildingRun printToString printArgsToString
  have hh : int.add (int.lit .i64 0) (int.lit .i64 8) = iobuffer.i 8 := rfl
  simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, List.forIn_cons, List.forIn_nil,
    strSizehint, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, hh,
    characterInitialBufferNative _ (by decide : 0 ≤ (iobuffer.i 8).val),
    show (iobuffer.i 8).val.toNat = 8 from rfl, sprintContext, printArg, EStateM.bind, EStateM.pure]
  unfold buildingCapture
  cases h : f (.plain ()) (appendState (List.replicate 8 0) 0) with
  | error e _ => rfl
  | ok result state =>
    cases result
    unfold liftBuffer
    cases ht : iobuffer.takestring state <;> simp only [EStateM.pure, ht]

private theorem buildingPairAction (f : JIO Unit Unit → BufferShowM Empty Unit) :
    buildingRun [buildingPrinter [], .other f] =
      buildingCapture (f (.plain ()) (appendState (List.replicate 16 0) 0)) := by
  unfold buildingRun printToString printArgsToString
  have hh : int.add (int.add (int.lit .i64 0) (int.lit .i64 8)) (int.lit .i64 8) =
      iobuffer.i 16 := rfl
  have hwrite : bufferBytes (E := Empty) (V := Unit) (iobuffer.i 0, iobuffer.i 0) []
      (.plain ()) (appendState (List.replicate 16 0) 0) =
        .ok () (appendState (List.replicate 16 0) 0) := rfl
  simp only [buildingPrinter, List.isEmpty_cons, Bool.false_eq_true, if_false, List.forIn_cons,
    List.forIn_nil, strSizehint, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure,
    hh, characterInitialBufferNative _ (by decide : 0 ≤ (iobuffer.i 16).val),
    show (iobuffer.i 16).val.toNat = 16 from rfl, sprintContext, printArg, EStateM.bind,
    EStateM.pure, hwrite]
  unfold buildingCapture
  cases h : f (.plain ()) (appendState (List.replicate 16 0) 0) with
  | error e _ => rfl
  | ok result state =>
    cases result
    unfold liftBuffer
    cases ht : iobuffer.takestring state <;> simp only [EStateM.pure, ht]

private theorem buildingSingle (tail : List UInt8) (h : (buildingPayload tail).length = 2 ^ 63) :
    buildingRun [buildingPrinter (buildingPayload tail)] =
      .ok ⟨List.replicate 8 0x61⟩ := by
  have run := buildingPayloadWrite tail h 8 (.inl rfl)
  have hw : bufferBytes (E := Empty) (V := Unit) (iobuffer.i 0, iobuffer.i 0)
      (buildingPayload tail) (.plain ()) (appendState (List.replicate 8 0) 0) =
      .ok () (appendState (List.replicate 8 0x61) 8) := by
    rw [bufferBytesPlain, writeBufferBytesPlain]
    exact discardBufferCount _ _ _ _ run
  rw [buildingPrinter, buildingSingleAction, hw]
  rfl

private theorem buildingPair (tail : List UInt8) (h : (buildingPayload tail).length = 2 ^ 63) :
    buildingRun [buildingPrinter [], buildingPrinter (buildingPayload tail)] =
      .ok ⟨List.replicate 16 0x61⟩ := by
  have run := buildingPayloadWrite tail h 16 (.inr rfl)
  have hw : bufferBytes (E := Empty) (V := Unit) (iobuffer.i 0, iobuffer.i 0)
      (buildingPayload tail) (.plain ()) (appendState (List.replicate 16 0) 0) =
      .ok () (appendState (List.replicate 16 0x61) 16) := by
    rw [bufferBytesPlain, writeBufferBytesPlain]
    exact discardBufferCount _ _ _ _ run
  change buildingRun [buildingPrinter [], .other _] = _
  rw [buildingPairAction, hw]
  rfl

/-- The reasonable tier permits callback payloads whose write count wraps.
The list of two printers reserves twice as much space as either singleton. -/
theorem buildingReasonableUnrestrictedPayload : ¬ StringBuildingReasonable := by
  intro spec
  let tail := List.replicate (2 ^ 63 - 16) (0x61 : UInt8)
  have h : (buildingPayload tail).length = 2 ^ 63 := by
    simp only [buildingPayload, tail, List.length_append, List.length_replicate]
  let xs := [buildingPrinter [], buildingPrinter (buildingPayload tail)]
  have reasonable : ∀ x ∈ xs, reasonableStrArg x := by
    intro x hx
    simp only [xs, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> trivial
  have prints : ∀ x ∈ xs, PrintsBytes (iobuffer.i 0, iobuffer.i 0) x := by
    intro x hx
    simp only [xs, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, fun _ => rfl⟩
  obtain ⟨outs, houts, hbytes⟩ := (spec
      JuliaLean.Proofs.base.intfuncs.exactDigitCallees (iobuffer.i 0, iobuffer.i 0)
      OpenBatch.unusedContextOps xs .none ⟨[]⟩
      (by decide) (by decide) (by decide) reasonable trivial
      (reasonableBytesFromLength [] (by decide)) prints).1
      ⟨List.replicate 16 0x61⟩ (buildingPair tail h)
  change (do
    let x ← buildingRun [buildingPrinter []]
    let y ← buildingRun [buildingPrinter (buildingPayload tail)]
    pure [x, y]) = .ok outs at houts
  rw [show buildingRun [buildingPrinter []] = .ok ⟨[]⟩ from rfl,
    buildingSingle tail h] at houts
  cases houts
  exact (by decide : (16 : Nat) ≠ 8) (congrArg List.length hbytes)

/-- The reasonable contract for `repr` imposes no limit on the returned
payload. A mathematical list whose length wraps to zero gives a model-domain
counterexample. -/
theorem sprintReasonableUnrestrictedPayload : ¬ SprintCaptureReasonable := by
  intro spec
  obtain ⟨bytes, nonempty, wrapped⟩ := sprintZeroPayload
  obtain ⟨out, run, output⟩ := spec.2.2.1 (E := Empty)
    (iobuffer.i 0, iobuffer.i 0) OpenBatch.unusedContextOps
    (fun _ : Unit => bytes) () (by decide) (by decide)
  rw [reprZeroWrappedWrite bytes wrapped] at run
  cases run
  exact nonempty output.symm

theorem sprintUnrestrictedPayload : ¬ SprintCapture :=
  fun full => sprintReasonableUnrestrictedPayload (SprintCaptureReasonable_weaken full)

private def joinSingletonIterator : IterOps Unit Unit Unit where
  iterate _ := some ((), ())
  iterateFrom _ _ := none

private theorem joinSingletonPlain {E V : Type}
    (printX printD : JIO Unit V → Unit → JoinM E Unit) :
    join3 joinSingletonIterator printX printD (.plain ()) () () = printX (.plain ()) () := by
  unfold join3
  change (printX (.plain ()) () >>= fun _ =>
    join3Loop joinSingletonIterator printX printD (.plain ()) () () ()) = _
  rw [join3Loop.eq_def]
  have unitPure : (fun _ : Unit => (pure () : JoinM E Unit)) = pure := by
    funext value
    cases value
    rfl
  change (printX (.plain ()) () >>= fun _ => pure ()) = _
  rw [unitPure, bind_pure]

private theorem joinedPrinterPlain (ds : JInt64 × JInt64) (bytes : List UInt8) :
    printBytes (liftPrims (bufferPrims (E := Empty) (V := Unit) ds)) (.plain ()) bytes =
      liftShow (bufferBytes ds bytes (.plain () : JIO Unit Unit)) := rfl

private theorem liftShowRunOk {E A : Type} (action : BufferShowM E A)
    (before after : iobuffer.BufferState) (value : A) (executed : action before = .ok value after) :
    (liftShow action before).run = some (.ok (value, after)) := by
  unfold liftShow
  rw [executed]
  rfl

private theorem joinSingletonZero (bytes : List UInt8)
    (wrapped : iobuffer.u bytes.length = iobuffer.u 0) :
    let p := liftPrims (bufferPrims (E := Empty) (V := Unit) (iobuffer.i 0, iobuffer.i 0))
    (join3 joinSingletonIterator (fun io (_ : Unit) => printBytes p io bytes)
      (fun io (_ : Unit) => printBytes p io []) (.plain ()) () () (appendState [] 0)).run =
        some (.ok ((), appendState [] 0)) := by
  dsimp only
  rw [joinSingletonPlain, joinedPrinterPlain]
  exact liftShowRunOk _ _ _ _ (printZeroWrappedWrite bytes wrapped)

private theorem joinZeroPayloadImpossible (bytes : List UInt8) (nonempty : bytes ≠ [])
    (final rest : iobuffer.BufferState)
    (joined : some (.ok ((), appendState [] 0) : Except (Error Empty) (Unit × iobuffer.BufferState)) =
      some (.ok ((), final)))
    (taken : iobuffer.takestring final = .ok bytes rest) : False := by
  have same : appendState [] 0 = final :=
    congrArg Prod.snd (Except.ok.inj (Option.some.inj joined))
  rw [← same, takeZeroBuffer] at taken
  have output := congrArg (fun result : EStateM.Result iobuffer.IOErr iobuffer.BufferState (List UInt8) =>
    match result with | .ok payload _ => payload | .error _ _ => []) taken
  exact nonempty output.symm

/-- The one-item join contract admits a mathematical byte vector whose
length wraps to zero in the native write. -/
theorem joinReasonableUnrestrictedPayload : ¬ JoinSpecReasonable := by
  intro spec
  obtain ⟨bytes, nonempty, wrapped⟩ := sprintZeroPayload
  let dims := (iobuffer.i 0, iobuffer.i 0)
  have iterates : IterOpsYields joinSingletonIterator () [()] := ⟨(), rfl, rfl⟩
  obtain ⟨⟨final, rest, joined, taken⟩, _⟩ := spec.2 (E := Empty) (V := Unit)
    dims joinSingletonIterator () [()] (fun _ => bytes) (fun _ : Unit => []) () ()
    (appendState [] 0) (by decide) (by decide) (by decide) iterates initialZeroBuffer
  exact joinZeroPayloadImpossible bytes nonempty final rest
    ((joinSingletonZero bytes wrapped).symm.trans joined) taken

theorem joinUnrestrictedPayload : ¬ JoinSpec :=
  fun full => joinReasonableUnrestrictedPayload (JoinSpecReasonable_weaken full)



namespace EscapeRoundtrip

open JuliaLean.Derived.StringsIOBuffer (cbBuf cbByte cbTakeString)
open JuliaLean.Show.EscRT

set_option maxRecDepth 20000
attribute [local irreducible] iobuffer.unsafeWrite iobuffer.writeByte

private def Emits {E : Type} (action : BufferShowM E Unit) (bytes : List UInt8) : Prop :=
  ∀ (data : List UInt8) (used : Nat), used ≤ data.length → data.length < 2 ^ 63 →
    used + bytes.length < 2 ^ 62 →
    ∃ out, action (cbBuf data used) = .ok () (cbBuf out (used + bytes.length)) ∧
      out.take (used + bytes.length) = data.take used ++ bytes ∧
      used + bytes.length ≤ out.length ∧ out.length < 2 ^ 63

private theorem emitsEmpty {E : Type} : Emits (pure () : BufferShowM E Unit) [] := by
  intro data used hu hc _
  change ∃ out, EStateM.Result.ok () (cbBuf data used) = .ok () (cbBuf out used) ∧
    out.take used = data.take used ++ [] ∧ used ≤ out.length ∧ out.length < 2 ^ 63
  exact ⟨data, rfl, by rw [List.append_nil], hu, hc⟩

private theorem emitsSeq {E : Type} {f g : BufferShowM E Unit} {xs ys : List UInt8}
    (hf : Emits f xs) (hg : Emits g ys) : Emits (f >>= fun _ => g) (xs ++ ys) := by
  intro data used hu hc ht
  rw [List.length_append] at ht ⊢
  obtain ⟨mid, hrun, hbytes, hlen, hcap⟩ := hf data used hu hc (by omega)
  obtain ⟨out, hrun', hbytes', hlen', hcap'⟩ :=
    hg mid (used + xs.length) hlen hcap (by omega)
  rw [Nat.add_assoc] at hrun' hbytes' hlen'
  refine ⟨out, ?_, ?_, hlen', hcap'⟩
  · simp only [Bind.bind, EStateM.bind, hrun, hrun']
  · rw [hbytes', hbytes, List.append_assoc]

private theorem discardLiftedOk {E α : Type} (f : iobuffer.M α)
    (state next : iobuffer.BufferState) (x : α) (h : f state = .ok x next) :
    ((liftBuffer f >>= fun _ => pure ()) : BufferShowM E Unit) state = .ok () next := by
  simp only [liftBuffer, Bind.bind, EStateM.bind, h, Pure.pure, EStateM.pure]

private theorem printBufferBytesEq {E V : Type} (ds : JInt64 × JInt64) (bs : List UInt8) :
    printBytes (bufferPrims (E := E) (V := V) ds) (.plain ()) bs =
      (liftBuffer (iobuffer.unsafeWrite bs) >>= fun _ => pure ()) := rfl

private theorem emitsBytes {E V : Type} (ds : JInt64 × JInt64) (bs : List UInt8) :
    Emits (printBytes (bufferPrims (E := E) (V := V) ds) (.plain ()) bs) bs := by
  rw [printBufferBytesEq]
  intro data used hu hc ht
  obtain ⟨out, hrun, hb, hn, hcap⟩ := roundtripBulkWrite bs data used hu hc ht
  rw [characterRunApply] at hrun
  exact ⟨out, discardLiftedOk (iobuffer.unsafeWrite bs) _ _ _ hrun, hb, hn, hcap⟩

private theorem emitsChar {E V : Type} (ds : JInt64 × JInt64) (c : JChar) :
    Emits (printChar (bufferCharIO (E := E) (V := V) ds) (.plain ()) c)
      (JuliaLean.Show.writeChar c) := by
  rw [← bytesNative]
  exact characterPrint ds c

private theorem emitsByte {E : Type} (b : UInt8) :
    Emits ((liftBuffer (iobuffer.writeByte b) >>= fun _ => pure ()) : BufferShowM E Unit) [b] := by
  intro data used hu hc ht
  obtain ⟨out, hrun, hb, hn, hcap⟩ :=
    cbByte b data used hu hc (by simpa only [List.length_singleton] using ht)
  rw [characterRunApply] at hrun
  exact ⟨out, discardLiftedOk (iobuffer.writeByte b) _ _ _ hrun, hb, hn, hcap⟩

private def nativeOutput {E V : Type} (ds : JInt64 × JInt64) :
    Output (bufferCharIO (E := StrIOError E) (V := V) ds) (.plain ()) where
  emits := Emits
  empty := emitsEmpty
  seq := emitsSeq
  char := emitsChar ds
  byte := emitsByte

private def nativeEncodeOutput {E V : Type} (ds : JInt64 × JInt64) :
    EncodeOutput (nativeOutput (E := E) (V := V) ds) where
  text s := emitsBytes ds (show.lit s)
  pair c d := by
    change Emits (lockedAll (bufferPrims ds) (.plain ()) _) _
    rw [unescapeUnlocked]
    simpa only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind, unescapeDiscardUnit] using
      (emitsSeq ((nativeOutput (E := E) (V := V) ds).char c)
        ((nativeOutput (E := E) (V := V) ds).char d))
  prefixed s bs := by
    change Emits (lockedAll (bufferPrims ds) (.plain ()) _) _
    rw [unescapeUnlocked]
    simpa only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind,
      unescapeDiscardUnit, printStr, printBytes, bufferCharIO] using
      (emitsSeq (emitsBytes (E := StrIOError E) (V := V) ds (show.lit s))
        (emitsBytes (E := StrIOError E) (V := V) ds bs))

private theorem capture {E V Ty : Type} (ds : JInt64 × JInt64) (a : AnyOps V Ty)
    (hint : JInt64) (hn : 0 ≤ hint.val) (f : JIO Unit V → Unit → BufferShowM E Unit)
    (bytes : List UInt8) (hbound : bytes.length < 2 ^ 62)
    (h : Emits (f (.plain ()) ()) bytes) :
    sprintIOBuffer (iobuffer.bitsConversions .i64) ds a .none hint f () = .ok ⟨bytes⟩ := by
  have hs := hint.property.2
  change hint.val ≤ 9223372036854775807 at hs
  let data := List.replicate hint.val.toNat (0 : UInt8)
  have hcap : data.length < 2 ^ 63 := by simp only [data, List.length_replicate]; omega
  have hnew : newBufferState (iobuffer.bitsConversions .i64) (some hint) = .ok (cbBuf data 0) :=
    characterInitialBufferNative hint hn
  obtain ⟨out, hrun, hbytes, _, _⟩ := h data 0 (by omega) hcap (by omega)
  obtain ⟨final, htake⟩ := cbTakeString out (0 + bytes.length) (by omega)
  rw [hbytes, List.take_zero, List.nil_append, characterRunApply] at htake
  exact OpenBatch.stagedSprintNone _ ds a hint f () _ _ final () bytes hnew hrun htake

private theorem inputClass (s : JString)
    (hr : ∀ c ∈ stringChars s, ¬ wellFormed c ∨ ∃ u, codepointOf c = some u ∧ u ≤ 0x10ffff) :
    ∀ c ∈ JuliaLean.Strings.chars s, IsA c ∨ IsX c ∨ IsM c := by
  rw [charsNative] at hr
  intro c hc
  apply classify c (chars_shape s c hc)
  rintro ⟨hm, ho, u, hcp, hu⟩
  have hw : wellFormed c := ⟨(overlongNative c).trans ho, (malformedNative c).trans hm⟩
  rcases hr c hc with hw' | ⟨n, hn, hnu⟩
  · exact hw' hw
  · unfold codepointOf at hn
    rw [(codepointNative hcp).1] at hn
    have he := Option.some.inj hn
    have hbig := UInt32.lt_iff_toNat_lt.mp hu
    change 1114111 < u.toNat at hbig
    omega

end EscapeRoundtrip

section
set_option maxRecDepth 4096
attribute [local irreducible] JuliaLean.Strings.chars JuliaLean.Show.writeChar

open EscapeRoundtrip in
private theorem roundtripInitialEncode {V : Type} (rt : strings.search.StringRuntime)
    (ds : JInt64 × JInt64) (P : strings.unicode.Utf8proc) (s : JString) (io : JIO Unit V) :
    escapeStringIO (strings.search.stringBasic rt)
        (bufferCharIO (E := StrIOError strings.search.NativeError) ds) P exactDigitCallees io
        s [asciiLit 0x22] [] false false =
      escapeLoop (E := strings.search.NativeError) (fun i => pure (JuliaLean.Strings.iterate s i))
        (bufferCharIO (E := StrIOError strings.search.NativeError) ds) P exactDigitCallees io
        [asciiLit 0x22] [] false false (s.bytes.length + 1 + 2)
        ⟨s.bytes.length + 1, JuliaLean.Strings.iterate s (JuliaLean.Strings.ix 1)⟩ := by
  unfold escapeStringIO
  rw [nativeState, pure_bind, nativeStep]

open EscapeRoundtrip in
private theorem roundtripInitialDecode {V : Type} (rt : strings.search.StringRuntime)
    (ds : JInt64 × JInt64) (s : JString) (io : JIO Unit V) :
    unescapeStringIO (strings.search.stringBasic rt)
        (bufferCharIO (E := StrIOError strings.search.NativeError) ds) io s [] =
      unescapeLoop (E := strings.search.NativeError) (fun i => pure (JuliaLean.Strings.iterate s i))
        (bufferCharIO (E := StrIOError strings.search.NativeError) ds) io [] (s.bytes.length + 1 + 2)
        ⟨s.bytes.length + 1, JuliaLean.Strings.iterate s (JuliaLean.Strings.ix 1)⟩ := by
  unfold unescapeStringIO
  rw [nativeState, pure_bind, nativeStep]

private theorem roundtripCaptureAtHint {E V Ty : Type}
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (idx : Except E JInt64)
    (hint : JInt64) (hlast : idx = .ok hint) (hn : 0 ≤ hint.val)
    (f : JIO Unit V → Unit → BufferShowM (StrIOError E) Unit) (bs : List UInt8)
    (hb : bs.length < 2 ^ 62) (hf : EscapeRoundtrip.Emits (f (.plain ()) ()) bs) :
    (do
      let n ← idx.mapError (fun e => Error.callback (StrIOError.string e))
      sprintIOBuffer (iobuffer.bitsConversions .i64) ds a .none n f ()) = .ok ⟨bs⟩ := by
  rw [hlast]
  exact EscapeRoundtrip.capture ds a hint hn f bs hb hf

open EscapeRoundtrip in
private theorem roundtripEncodeCapture {V Ty : Type} (rt : strings.search.StringRuntime)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (P : strings.unicode.Utf8proc) (s : JString)
    (cs : List JChar) (hs : JuliaLean.Strings.chars s = cs)
    (hclass : ∀ c ∈ cs, JuliaLean.Show.EscRT.IsA c ∨ JuliaLean.Show.EscRT.IsX c ∨ JuliaLean.Show.EscRT.IsM c)
    (hbound : ((escapeChars P cs).flatMap JuliaLean.Show.writeChar).length < 2 ^ 62) :
    escapeDefault rt ds a P s = .ok ⟨(escapeChars P cs).flatMap JuliaLean.Show.writeChar⟩ := by
  obtain ⟨hint, hlast, hhint⟩ := lastHint rt s
  let f := fun (io : JIO Unit V) (_ : Unit) =>
    escapeStringIO (strings.search.stringBasic rt)
      (bufferCharIO (E := StrIOError strings.search.NativeError) ds) P
      JuliaLean.Proofs.base.intfuncs.exactDigitCallees io
      s [asciiLit 0x22] [] false false
  have htrace := initialTrace s
  rw [hs] at htrace
  have hfuel := traceLength _ _ _ htrace
  change cs.length ≤ s.bytes.length + 1 at hfuel
  have hn : cs.length ≤ s.bytes.length + 1 + 2 := by omega
  have hf : Emits (f (.plain ()) ()) ((escapeChars P cs).flatMap JuliaLean.Show.writeChar) := by
    dsimp only [f]
    rw [roundtripInitialEncode rt ds P s (.plain ())]
    exact encodeLoopNative (nativeEncodeOutput ds) P _ _ _ cs htrace hn hclass
  exact roundtripCaptureAtHint ds a _ hint hlast hhint f _ hbound hf

open EscapeRoundtrip in
private theorem roundtripDecodeCapture {V Ty : Type} (rt : strings.search.StringRuntime)
    (ds : JInt64 × JInt64) (a : AnyOps V Ty) (s : JString) (cs : List JChar)
    (hs : JuliaLean.Strings.chars s = cs) (bs : List UInt8) (hbound : bs.length < 2 ^ 62)
    (hdecode : ∀ n, cs.length < n → JuliaLean.Show.unescLoop [] n cs = .ok bs) :
    unescapeDefault rt ds a s = .ok ⟨bs⟩ := by
  obtain ⟨hint, hlast, hhint⟩ := lastHint rt s
  let f := fun (io : JIO Unit V) (_ : Unit) =>
    unescapeStringIO (strings.search.stringBasic rt)
      (bufferCharIO (E := StrIOError strings.search.NativeError) ds) io s []
  have htrace := initialTrace s
  rw [hs] at htrace
  have hfuel := traceLength _ _ _ htrace
  change cs.length ≤ s.bytes.length + 1 at hfuel
  have hn : cs.length < s.bytes.length + 1 + 2 := by omega
  have hf : Emits (f (.plain ()) ()) bs := by
    dsimp only [f]
    rw [roundtripInitialDecode rt ds s (.plain ())]
    exact decodeLoopNative (nativeOutput ds) _ _ _ cs bs htrace (hdecode _ hn)
  exact roundtripCaptureAtHint ds a _ hint hlast hhint f bs hbound hf

open EscapeRoundtrip JuliaLean.Show.EscRT in
theorem EscapeRoundTripInRangeReasonable_proven : EscapeRoundTripInRangeReasonable := by
  intro V Ty rt ds a P s _ _ hsize hrange
  let chars := JuliaLean.Strings.chars s
  let esc := escapeChars P chars
  let bytes := esc.flatMap JuliaLean.Show.writeChar
  have hcls : ∀ c ∈ chars, IsA c ∨ IsX c ∨ IsM c := inputClass s hrange
  have hs : s.bytes.length ≤ 2 ^ 31 := hsize.1
  obtain ⟨hcomplete, hbound, _, hdecode⟩ := escapeCharsOk P chars hcls
  have original : chars.flatMap JuliaLean.Show.writeChar = s.bytes := (JuliaLean.Show.chars_spec s).1
  rw [original] at hbound
  have he : bytes.length < 2 ^ 62 := by change bytes.length ≤ 4 * s.bytes.length at hbound; omega
  let t : JString := ⟨bytes, he⟩
  have htb : t.bytes = esc.flatMap JuliaLean.Show.writeChar := rfl
  have ht : JuliaLean.Strings.chars t = esc := chars_of_complete t esc htb hcomplete
  have enc := roundtripEncodeCapture rt ds a P s chars rfl hcls he
  have dec := roundtripDecodeCapture rt ds a t esc ht s.bytes (by omega) (by
    intro n hn
    rw [← original]
    exact hdecode n hn)
  exact ⟨⟨bytes⟩, t, enc, rfl, ⟨s.bytes⟩, dec, rfl⟩

theorem EscapeRoundTripValidReasonable_proven : EscapeRoundTripValidReasonable := by
  intro V Ty rt ds a P s hd hd' hs hr
  exact EscapeRoundTripInRangeReasonable_proven rt ds a P s hd hd' hs
    (fun c hc => .inr (hr c hc).2)

end
end JuliaLean.Proofs.base.strings.io

namespace JuliaLean.Proofs.base.strings.io
open JuliaLean.Registry
def entries : List Entry :=
  [ { id := "showcov-strings-print-locking", juliaFile := "base/strings/io.jl"
      juliaFns := ["print(::IO, x)", "print(::IO, xs...)", "println(::IO, xs...)"]
      statement := "Print writes shown values in order, returns nothing, propagates show failures, and restores the stream lock."
      source := "base/strings/io.jl:32-77", status := .proven, prop := ``PrintLocking, thm := some ``JuliaLean.Derived.Topic8.Group8.ShowcovStringsPrintLocking_proven }
  , { id := "showcov-strings-sprint", juliaFile := "base/strings/io.jl"
      juliaFns := ["sprint(::Function, args...)", "repr(x)", "limitrepr(x)"]
      statement := "sprint captures the callback's stream writes and propagates its errors; repr uses show and limitrepr adds the limit context."
      rprop := some ``JuliaLean.Proofs.base.strings.io.SprintCaptureReasonable, rweaken := some ``JuliaLean.Proofs.base.strings.io.SprintCaptureReasonable_weaken,
      source := "base/strings/io.jl:104-114,284-286", status := .todo, prop := ``SprintCapture,
      notes := "Both tiers permit repr payload lengths outside the native write-count domain." }
  , { id := "showcov-strings-sizehint-output", juliaFile := "base/strings/io.jl"
      rprop := some ``JuliaLean.Proofs.base.strings.io.SizeHintSpecReasonable,
      rweaken := some ``JuliaLean.Proofs.base.strings.io.SizeHintSpecReasonable_weaken
      juliaFns := ["sprint(::Function, args...)", "_str_sizehint(x)", "print_to_string(xs...)"]
      statement := "Size hints are lower bounds for allocation; changing a hint leaves sprint and print_to_string output unchanged."
      source := "base/strings/io.jl:104-148", status := .refuted, prop := ``SizeHintSpec
      thm := some ``OpenBatch.SizeHintSpec_refuted,
      rstatus := .refuted, rthm := some ``OpenBatch.SizeHintSpecReasonable_refuted,
      issue := "No matching JuliaLang/julia issue found (sprint sizehint io.data); #54372 concerns takestring!.",
      notes := "A callback that writes only when the backing storage is empty returns \"a\" at hint zero and \"\" at hint one on Julia 1.13.2 and f755f49a. The callback observes allocation capacity (base/iobuffer.jl:33-35,246-269)." }
  , { id := "showcov-strings-building", juliaFile := "base/strings/io.jl"
      juliaFns := ["string_with_env(env, xs...)", "string(xs...)", "string(::Symbol)"]
      statement := "String builders concatenate printed forms in order and propagate user show errors."
      rprop := some ``JuliaLean.Proofs.base.strings.io.StringBuildingReasonable, rweaken := some ``JuliaLean.Proofs.base.strings.io.StringBuildingReasonable_weaken,
      source := "base/strings/io.jl:150-188", status := .todo, prop := ``StringBuilding, notes := "Prop quantifies over byte counts beyond the native string domain; requires realizable length bound." }
  , { id := "showcov-strings-writes", juliaFile := "base/strings/io.jl"
      juliaFns := ["print(::IO, ::AbstractString)", "write(::IO, ::AbstractString)", "write(::IO, ::Union{String,SubString{String}})", "print(::IO, ::Union{String,SubString{String}})"]
      statement := "Abstract strings print each character; writes append the complete bytes and return their byte count."
      source := "base/strings/io.jl:192-193,242-246", status := .proven, prop := ``StringWrites, thm := some ``StringOutput.StringWrites_proven
      notes := "Prop covers recording-stream abstract writes and concrete prints only; prose also promises concrete write bytes and counts." }
  , { id := "showcov-strings-quoted", juliaFile := "base/strings/io.jl"
      juliaFns := ["show(::IO, ::AbstractString)", "print_quoted(::IO, ::AbstractString)"]
      statement := "String show encloses escaped content in double quotes and escapes quotes and interpolation markers."
      source := "base/strings/io.jl:194,491-495", status := .proven, prop := ``QuotedString, thm := some ``StringOutput.QuotedString_proven }
  , { id := "showcov-strings-limited", juliaFile := "base/strings/io.jl"
      rprop := some ``JuliaLean.Proofs.base.strings.io.LimitedShowReasonable,
      rweaken := some ``JuliaLean.Proofs.base.strings.io.LimitedShowReasonable_weaken,
      rstatus := .refuted,
      rthm := some ``JuliaLean.Proofs.base.strings.io.OpenBatch.LimitedWitness.LimitedShowReasonable_refuted,
      juliaFns := ["show(::IO, MIME\"text/plain\", ::AbstractString)", "skip_text(skip)"]
      statement := "Elided output appends the shown head, marker, and shown tail to any stream, within the display width."
      source := "base/strings/io.jl:197-236", status := .refuted, prop := ``LimitedShow
      thm := some ``OpenBatch.LimitedWitness.LimitedShow_refuted
      issue := "None found; see searches in bugs/showcov-strings-limited.yaml." }
  , { id := "showcov-strings-join", juliaFile := "base/strings/io.jl"
      juliaFns := ["join(::IO, iterator, delim, last)", "join(::IO, iterator, delim)", "_join_preserve_annotations(iterator, args...)", "_join_preserve_annotations(::Tuple, args...)", "join(iterator)", "join(iterator, delim)", "join(iterator, delim, last)"]
      statement := "join preserves iteration order, places delimiters between items, and uses last only for the final pair."
      rprop := some ``JuliaLean.Proofs.base.strings.io.JoinSpecReasonable, rweaken := some ``JuliaLean.Proofs.base.strings.io.JoinSpecReasonable_weaken,
      source := "base/strings/io.jl:330-391", status := .todo, prop := ``JoinSpec
      notes := "Prop omits the annotation-preserving branch and permits outputs beyond the native string-size domain." }
  , { id := "show-escape-roundtrip-in-range", juliaFile := "base/strings/io.jl"
      juliaFns := ["escape_string(::AbstractString)", "unescape_string(::AbstractString)"]
      statement := "Default escape and unescape round-trip strings whose Unicode escapes stay within U+10FFFF, without a byte-length restriction."
      rprop := some ``JuliaLean.Proofs.base.strings.io.EscapeRoundTripInRangeReasonable, rweaken := some ``JuliaLean.Proofs.base.strings.io.EscapeRoundTripInRangeReasonable_weaken,
      rstatus := .proven, rthm := some ``EscapeRoundTripInRangeReasonable_proven,
      source := "base/strings/io.jl:459-489,532-593", status := .todo, prop := ``EscapeRoundTripInRange
      notes := "The encoder returns JuliaString, while the installed decoder requires a JString with fewer than 2^62 bytes. Native decoding of the actual returned value requires a carrier and iterator covering the native output domain." }
  , { id := "show-escape-above-unicode", juliaFile := "base/strings/io.jl"
      juliaFns := ["escape_string(::AbstractString)", "unescape_string(::AbstractString)"]
      statement := "Default escape_string and unescape_string round-trip every String, including invalid UTF-8."
      source := "base/strings/io.jl:400-457 (escape_string docstring; invalid UTF-8 example)"
      status := .refuted, prop := ``EscapeRoundTripAll, thm := some ``EscapeRoundTripAll_refuted,
      rprop := some ``JuliaLean.Proofs.base.strings.io.EscapeRoundTripAllReasonable, rweaken := some ``JuliaLean.Proofs.base.strings.io.EscapeRoundTripAllReasonable_weaken,
      rstatus := .refuted, rthm := some ``EscapeRoundTripAllReasonable_refuted,
      issue := "Related issue #54396; duplicate searches recorded in bugs/show-escape-above-unicode.yaml." }
  , { id := "show-escape-valid-roundtrip", juliaFile := "base/strings/io.jl"
      juliaFns := ["escape_string(::AbstractString)", "unescape_string(::AbstractString)"]
      statement := "Default escaping and unescaping round-trip valid strings whose characters are within Unicode's code-point range."
      rprop := some ``JuliaLean.Proofs.base.strings.io.EscapeRoundTripValidReasonable, rweaken := some ``JuliaLean.Proofs.base.strings.io.EscapeRoundTripValidReasonable_weaken,
      rstatus := .proven, rthm := some ``EscapeRoundTripValidReasonable_proven,
      source := "base/strings/io.jl:459-489,532-593", status := .todo, prop := ``EscapeRoundTripValid
      notes := "The encoder can produce more bytes than the JString input adapter admits even from valid input. Proving the full round trip requires a native decoder binding for the actual returned value." }
  , { id := "show-escape-ascii-output", juliaFile := "base/strings/io.jl"
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.strings.io.EscapeAsciiOutputReasonable_proven,
      juliaFns := ["escape_string(::AbstractString; ascii=true)"]
      statement := "With ASCII esc and keep sets, ascii=true emits only ASCII bytes for either fullhex value."
      rprop := some ``JuliaLean.Proofs.base.strings.io.EscapeAsciiOutputReasonable, rweaken := some ``JuliaLean.Proofs.base.strings.io.EscapeAsciiOutputReasonable_weaken,
      source := "base/strings/io.jl:418-419,459-486", status := .proven, prop := ``EscapeAsciiOutput
      thm := some ``EscapeAsciiOutput_proven }
  , { id := "showcov-strings-escape-helpers", juliaFile := "base/strings/io.jl"
      juliaFns := ["need_full_hex(::Union{Nothing,AbstractChar})", "escape_nul(::Union{Nothing,AbstractChar})", "escape_string(::IO, ::AbstractString)"]
      statement := "Non-printable non-ASCII characters are escaped; printable ones stay literal unless ascii=true, while esc, keep, and fullhex follow source order."
      rprop := some ``JuliaLean.Proofs.base.strings.io.EscapeOptionsReasonable, rweaken := some ``JuliaLean.Proofs.base.strings.io.EscapeOptionsReasonable_weaken,
      source := "base/strings/io.jl:395-397,459-486", status := .refuted, prop := ``EscapeOptions
      thm := some ``EscapeOptions_refuted,
      rstatus := .refuted, rthm := some ``EscapeOptionsReasonable_refuted,
      issue := "No direct duplicate; related #59800 and #54343 and PR #61625. See bugs/missingchar-isvalid-overlength.yaml." }
  , { id := "showcov-strings-unescape-spec", juliaFile := "base/strings/io.jl"
      juliaFns := ["unescape_string(::IO, ::AbstractString)", "unescape_string(::AbstractString)"]
      statement := "unescape_string decodes kept pairs, standard escapes, hex bytes, Unicode escapes, and octal bytes."
      rprop := some ``JuliaLean.Proofs.base.strings.io.UnescapeOptionsReasonable, rweaken := some ``JuliaLean.Proofs.base.strings.io.UnescapeOptionsReasonable_weaken,
      source := "base/strings/io.jl:500-593", status := .proven, prop := ``UnescapeOptions,
      thm := some ``UnescapeOptions_proven,
      rstatus := .proven, rthm := some ``UnescapeOptionsReasonable_proven }
  , { id := "showcov-strings-b-string-codeunits", juliaFile := "base/strings/io.jl"
      juliaFns := ["b_str(::String)"]
      statement := "The String-only byte-string macro returns a CodeUnits vector containing exactly the unescaped bytes."
      source := "base/strings/io.jl:613-616", status := .proven, prop := ``ByteStringMacro, thm := some ``JuliaLean.Derived.Topic4.Group19.ShowcovStringsBStringCodeunits_proven }
  , { id := "showcov-strings-raw-escape", juliaFile := "base/strings/io.jl"
      juliaFns := ["raw_str(s)", "escape_raw_string(::IO, ::AbstractString, ::Char)", "escape_raw_string(::AbstractString, ::Char)"]
      statement := "Raw-string escaping doubles backslashes before delimiters and at the end, while raw_str returns its input."
      rprop := some ``JuliaLean.Proofs.base.strings.io.RawStringSpecReasonable, rweaken := some ``JuliaLean.Proofs.base.strings.io.RawStringSpecReasonable_weaken,
      source := "base/strings/io.jl:643-697", status := .todo, prop := ``RawStringSpec, notes := "Prop uses a positive mathematical inserted count where source branches on an Int64-wrapped count.",
      rstatus := .proven, rthm := some ``RawStringSpecReasonable_proven }
  , { id := "showcov-strings-char-vectors", juliaFile := "base/strings/io.jl"
      juliaFns := ["String(::AbstractVector{Char})", "String(::AbstractVector{<:AbstractChar})", "AnnotatedString(::AbstractVector{<:AbstractChar})"]
      statement := "Character-vector constructors preserve character order and byte-counted annotation regions."
      source := "base/strings/io.jl:805-847; base/strings/substring.jl:215-231",
      status := .todo, prop := ``CharacterVectors,
      notes := "The native byte count can wrap before allocation; the full statement promises a successful string for every mathematical list.",
      rprop := some ``CharacterVectorsReasonable, rweaken := some ``CharacterVectorsReasonable_weaken,
      rstatus := .proven, rthm := some ``CharacterVectorsReasonable_proven }
  , { id := "memsafety-strings-io-wrap", juliaFile := "base/strings/io.jl"
      juliaFns := ["IOBuffer(::String)", "IOBuffer(::SubString{String})"]
      statement := "String IOBuffer views wrap the parent bytes as read-only; SubString views use their stored byte offset and length."
      rprop := some ``JuliaLean.Proofs.base.strings.io.StringIOViewsReasonable, rweaken := some ``JuliaLean.Proofs.base.strings.io.StringIOViewsReasonable_weaken,
      source := "base/strings/io.jl:288-307", status := .proven, prop := ``StringIOViews,
      thm := some ``StringIOViews_proven,
      rstatus := .proven, rthm := some ``StringIOViewsReasonable_proven }
  ]

end JuliaLean.Proofs.base.strings.io
