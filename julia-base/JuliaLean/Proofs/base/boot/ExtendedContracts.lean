import JuliaLean.Proofs.base.boot
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.boot.ExtendedContracts

open JuliaLean JuliaLean.Registry JuliaLean.Reasonable
open JuliaLean.BootCov JuliaLean.BootCov.Types JuliaLean.BootCov.Objects
open JuliaLean.BootCov.Arrays JuliaLean.BootCov.Macros JuliaLean.BootCov.Misc

private def BinderAt (id : Nat) (name : String) (lower upper body : JType) : Prop :=
  let var := JType.tvar id name lower upper
  unionAllCtor var var = .ok upper ∧
  (hasTypevar body var = false →
    (∀ T N, body ≠ .vararg T N) → (∀ k, body ≠ .intParam k) →
    (∀ s, body ≠ .names s) → (∀ s, body ≠ .other s) → unionAllCtor var body = .ok body)

def Binder : Prop := ∀ id name lower upper body, BinderAt id name lower upper body

def BinderReasonable : Prop := ∀ (id : Nat) name lower upper body,
  ReasonableInt (Int.ofNat id) → BinderAt id name lower upper body

theorem binder_proven : Binder := by
  intro id name lower upper body
  refine ⟨typeVarUnionAll.2.2.2.2.2.2.1 id name lower upper, ?_⟩
  intro absent nonVararg nonInt nonNames nonOther
  cases body with
  | vararg T N => exact False.elim (nonVararg T N rfl)
  | intParam k => exact False.elim (nonInt k rfl)
  | names s => exact False.elim (nonNames s rfl)
  | other s => exact False.elim (nonOther s rfl)
  | tvar j n lb ub =>
    have different : j ≠ id := by
      intro same; subst j
      simp [hasTypevar, freeVars, varId] at absent
    simp [unionAllCtor, typeUnionall, different, absent]
  | _ => simp [unionAllCtor, typeUnionall, absent]

theorem binder_weaken : Binder → BinderReasonable := fun p id name lo hi body _ => p id name lo hi body

private def AppAt (apply : JType → List JType → R JType) (head : JType) (params : List JType) : Prop :=
  params.any containsTypeapp = true →
    applyTypeOrTypeapp apply head params = .ok (params.foldl (fun h p => .typeApp h p) head)

def App : Prop := ∀ apply head params, AppAt apply head params

def AppReasonable : Prop := ∀ apply head (params : List JType),
  ReasonableAxis 1 params.length → AppAt apply head params

theorem app_proven : App := by
  intro apply head params hit
  cases head <;> simp [applyTypeOrTypeapp, hit, typeAppChain] <;> rfl

theorem app_weaken : App → AppReasonable := fun p apply head params _ => p apply head params

private def WeakAt (value : JVal) : Prop :=
  getfieldObj weakRef0 1 = .ok .nothing ∧ getfieldObj (weakRef1 value) 1 = .ok value

def Weak : Prop := ∀ value, WeakAt value

def WeakReasonable : Prop := ∀ n : Int, ReasonableInt n → WeakAt (.int n)

theorem weak_proven : Weak := fun _ => ⟨rfl, rfl⟩
theorem weak_weaken : Weak → WeakReasonable := fun p n _ => p (.int n)

private def VectorElementAt (value : JVal) : Prop :=
  getfieldObj (vecElement value) 1 = .ok value ∧ isdefinedObj (vecElement value) 2 = false

def VectorElement : Prop := ∀ value, VectorElementAt value

def VectorElementReasonable : Prop := ∀ n : Int, ReasonableInt n → VectorElementAt (.int n)

theorem vectorElement_proven : VectorElement := fun _ => ⟨rfl, rfl⟩
theorem vectorElement_weaken : VectorElement → VectorElementReasonable := fun p n _ => p (.int n)

private def ModuleAt (name : String) (std names : Bool) : Prop :=
  (moduleCtor name std names).name = name ∧
    (moduleCtor name std names).stdImports = std ∧ (moduleCtor name std names).defaultNames = names ∧
    moduleCtor = moduleCtor "anonymous" true true

def ModuleDefaults : Prop := ∀ name std names, ModuleAt name std names

def ModuleDefaultsReasonable : Prop := ∀ (name : String) std names,
  ReasonableAxis 1 name.toUTF8.size → ModuleAt name std names

theorem moduleDefaults_proven : ModuleDefaults := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
theorem moduleDefaults_weaken : ModuleDefaults → ModuleDefaultsReasonable := fun p n a b _ => p n a b

private def AllocAt (maxLen : Nat) (dims : List JInt64) : Prop :=
  maxLen < 2 ^ 63 →
  (∀ a, arrayTUndefTuple maxLen dims = .ok a → a.dims = dims ∧
    (a.ref.mem.length : Int) = prodVals dims ∧ a.ref.off = 0 ∧ ∀ d ∈ dims, 0 ≤ d.val) ∧
  (∀ e, arrayTUndefTuple maxLen dims = .error e → ∃ msg, e = .argument msg)

def Alloc : Prop := ∀ maxLen dims, AllocAt maxLen dims

def AllocReasonable : Prop := ∀ (maxLen : Nat) (dims : List JInt64),
  ReasonableShape (dims.map Subtype.val) → AllocAt maxLen dims

theorem alloc_proven : Alloc := by
  intro maxLen dims valid
  exact ⟨(arrayCtorShape maxLen valid dims).1, (arrayCtorShape maxLen valid dims).2.1⟩

theorem alloc_weaken : Alloc → AllocReasonable := fun p maxLen dims _ => p maxLen dims

private def ConversionsAt (conv : String → Nat → A → B) (observe : B → Nat)
    (getElt : B → String) (sourceElt targetElt : String) (rank : Nat) (a : A) : Prop :=
  (∀ elt, observe (conv elt rank a) = rank ∧ getElt (conv elt rank a) = elt) →
  (observe (arrayFromAbstract conv sourceElt rank a) = rank ∧
    getElt (arrayFromAbstract conv sourceElt rank a) = sourceElt) ∧
  (observe (arrayOf conv sourceElt rank a) = rank ∧ getElt (arrayOf conv sourceElt rank a) = sourceElt) ∧
  (observe (arrayTOf conv targetElt rank a) = rank ∧ getElt (arrayTOf conv targetElt rank a) = targetElt) ∧
  (observe (abstractArrayTOf conv targetElt rank a) = rank ∧
    getElt (abstractArrayTOf conv targetElt rank a) = targetElt)

def Conversions : Prop := ∀ {A B : Type} (conv : String → Nat → A → B) observe getElt sourceElt targetElt rank a,
  ConversionsAt conv observe getElt sourceElt targetElt rank a

def ConversionsReasonable : Prop := ∀ {A B : Type} (conv : String → Nat → A → B) observe getElt sourceElt targetElt
    (rank : Nat) a, ReasonableInt (Int.ofNat rank) → ConversionsAt conv observe getElt sourceElt targetElt rank a

theorem conversions_proven : Conversions := by
  intro A B conv observe getElt sourceElt targetElt rank a valid
  exact ⟨valid sourceElt, valid sourceElt, valid targetElt, valid targetElt⟩

theorem conversions_weaken : Conversions → ConversionsReasonable :=
  fun p {_ _} conv observe getElt sourceElt targetElt rank a _ => p conv observe getElt sourceElt targetElt rank a

private def SymbolAt (bytes : List Nat) : Prop :=
  (0 ∉ bytes → bytes.length ≤ maxSymbolNameLength → symbolN bytes = .ok bytes) ∧
  (0 ∈ bytes → symbolN bytes = .error (.argument "Symbol name may not contain \\0")) ∧
  (0 ∉ bytes → maxSymbolNameLength < bytes.length → symbolN bytes = .error (.argument "Symbol name too long"))

def SymbolBytes : Prop := ∀ bytes, SymbolAt bytes

def SymbolBytesReasonable : Prop := ∀ (bytes : List Nat), ReasonableAxis 1 bytes.length → SymbolAt bytes

theorem symbolBytes_proven : SymbolBytes := by
  intro bytes
  refine ⟨?_, ?_, ?_⟩
  · intro noNul len; simp [symbolN, List.contains_iff_mem, noNul, Nat.not_lt.mpr len]
  · intro nul; simp [symbolN, List.contains_iff_mem, nul]
  · intro noNul len; simp [symbolN, List.contains_iff_mem, noNul, len]

theorem symbolBytes_weaken : SymbolBytes → SymbolBytesReasonable := fun p bytes _ => p bytes

private abbrev DocHook := JVal → String → List JVal → JVal

private def DocsAt (old next : DocHook) (src : JVal) (md : String) (args : List JVal) : Prop :=
  let (installed, returned) := atdocBang old next
  returned = next ∧
  (∀ payload, next src md args = .expr "escape" payload →
    docMacro installed src md args = .expr "escape" payload) ∧
  ((∀ payload, next src md args ≠ .expr "escape" payload) →
    docMacro installed src md args = .expr "escape"
      [.expr "hygienic-scope" [next src md args, .module_ "Core", src]])

def Docs : Prop := ∀ old next src md args, DocsAt old next src md args

def DocsReasonable : Prop := ∀ old next src md (args : List JVal),
  ReasonableAxis 1 args.length → DocsAt old next src md args

theorem docs_proven : Docs := by
  intro old next src md args
  refine ⟨rfl, ?_, ?_⟩
  · intro payload escaped
    simp [atdocBang, docMacro, escaped]
  · intro notEscaped
    change docMacro next src md args = _
    simp only [docMacro]

theorem docs_weaken : Docs → DocsReasonable := fun p old next src md args _ => p old next src md args

private def WritesAt (io : CoreIO) (bs : List Nat) (nb byte : Nat) (s : Out) : Prop :=
  let out := unsafeWrite io bs nb s
  let one := writeByte io byte s
  let text := writeString io bs s
  out.1 = nb ∧ one.1 = 1 ∧ text.1 = bs.length ∧
  (match io with
    | .stdout => out.2.out = s.out ++ bs.take nb ∧ out.2.err = s.err ∧
        one.2.out = s.out ++ [byte] ∧ one.2.err = s.err ∧
        text.2.out = s.out ++ bs ∧ text.2.err = s.err
    | .stderr => out.2.err = s.err ++ bs.take nb ∧ out.2.out = s.out ∧
        one.2.err = s.err ++ [byte] ∧ one.2.out = s.out ∧
        text.2.err = s.err ++ bs ∧ text.2.out = s.out)

def Writes : Prop := ∀ io bs nb byte s, WritesAt io bs nb byte s

def WritesReasonable : Prop := ∀ io (bs : List Nat) (nb byte : Nat) s,
  ReasonableAxis 1 bs.length → ReasonableInt (Int.ofNat nb) → ReasonableInt (Int.ofNat byte) → WritesAt io bs nb byte s

theorem writes_proven : Writes := by
  intro io bs nb byte s
  cases io <;> simp [WritesAt, unsafeWrite, writeByte, writeString, emit]

theorem writes_weaken : Writes → WritesReasonable := fun p io bs nb byte s _ _ _ => p io bs nb byte s

private def PrintingAt (showBytes : PrintArg → List Nat) (args : List PrintArg) (old : Out) : Prop :=
  let bytes := args.flatMap (printBytes showBytes)
  (print0 showBytes args old).out = old.out ++ bytes ∧ (print0 showBytes args old).err = old.err ∧
  (printlnStdout showBytes args old).out = old.out ++ bytes ++ [10] ∧
    (printlnStdout showBytes args old).err = old.err

def Printing : Prop := ∀ showBytes args old, PrintingAt showBytes args old

def PrintingReasonable : Prop := ∀ showBytes (args : List PrintArg) old,
  ReasonableAxis 1 args.length → PrintingAt showBytes args old

theorem printing_proven : Printing := by
  intro showBytes args old
  simp [PrintingAt, print0, printlnStdout, printlnN, println0, printN_append, writeByte, emit]

theorem printing_weaken : Printing → PrintingReasonable := fun p showBytes args old _ => p showBytes args old

private def TupleAt (names : List String) (args : List JVal) : Prop :=
  (∀ xs, namedTupleNames names args = .ok xs → xs.map Prod.fst = names ∧ xs.map Prod.snd = args) ∧
  (names.length ≠ args.length → ∃ msg, namedTupleNames names args = .error (.error msg))

def TupleFields : Prop := ∀ names args, TupleAt names args

def TupleFieldsReasonable : Prop := ∀ (names : List String) (args : List JVal),
  ReasonableAxis 1 names.length → ReasonableAxis 1 args.length → TupleAt names args

private theorem zip_fields {A B : Type} (a : List A) (b : List B) (same : a.length = b.length) :
    (a.zip b).map Prod.fst = a ∧ (a.zip b).map Prod.snd = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at same
    | cons y ys =>
      obtain ⟨first, second⟩ := ih ys (by simpa using same)
      simp [first, second]

theorem tupleFields_proven : TupleFields := by
  intro names args
  refine ⟨?_, namedTupleCtors.2.1 names args⟩
  intro xs run
  by_cases same : names.length = args.length
  · rw [namedTupleCtors.1 names args same] at run
    cases run
    exact zip_fields names args same
  · obtain ⟨msg, err⟩ := namedTupleCtors.2.1 names args same
    rw [err] at run
    cases run

theorem tupleFields_weaken : TupleFields → TupleFieldsReasonable := fun p names args _ _ => p names args

private def OrderAt {A : Type} (sub : A → A → Bool) (x y z : A) : Prop :=
  (sub z y = true → sub y x = true → sub z x = true) →
  supertypeOf sub x y = true → supertypeOf sub y z = true → supertypeOf sub x z = true

def Order : Prop := ∀ {A : Type} (sub : A → A → Bool) x y z, OrderAt sub x y z

def OrderReasonable : Prop := ∀ (sub : Int → Int → Bool) x y z,
  ReasonableInt x → ReasonableInt y → ReasonableInt z → OrderAt sub x y z

theorem order_proven : Order := fun _ _ _ _ trans xy yz => trans yz xy

theorem order_weaken : Order → OrderReasonable := fun p sub x y z _ _ _ => p sub x y z

private def NotIdentityAt {A : Type} (egal : A → A → Bool) (a b : A) : Prop :=
  (egal a b = egal b a → notEgal egal a b = notEgal egal b a) ∧
  (egal a a = true → notEgal egal a a = false)

def NotIdentity : Prop := ∀ {A : Type} (egal : A → A → Bool) a b, NotIdentityAt egal a b

def NotIdentityReasonable : Prop := ∀ (egal : Int → Int → Bool) a b,
  ReasonableInt a → ReasonableInt b → NotIdentityAt egal a b

theorem notIdentity_proven : NotIdentity := by
  intro A egal a b
  refine ⟨?_, ?_⟩ <;> intro h <;> simp [notEgal, h]

theorem notIdentity_weaken : NotIdentity → NotIdentityReasonable := fun p egal a b _ _ => p egal a b

theorem binder_reasonable : BinderReasonable := binder_weaken binder_proven
theorem app_reasonable : AppReasonable := app_weaken app_proven
theorem weak_reasonable : WeakReasonable := weak_weaken weak_proven
theorem vectorElement_reasonable : VectorElementReasonable := vectorElement_weaken vectorElement_proven
theorem moduleDefaults_reasonable : ModuleDefaultsReasonable := moduleDefaults_weaken moduleDefaults_proven
theorem alloc_reasonable : AllocReasonable := alloc_weaken alloc_proven
theorem conversions_reasonable : ConversionsReasonable := conversions_weaken conversions_proven
theorem symbolBytes_reasonable : SymbolBytesReasonable := symbolBytes_weaken symbolBytes_proven
theorem docs_reasonable : DocsReasonable := docs_weaken docs_proven
theorem writes_reasonable : WritesReasonable := writes_weaken writes_proven
theorem printing_reasonable : PrintingReasonable := printing_weaken printing_proven
theorem tupleFields_reasonable : TupleFieldsReasonable := tupleFields_weaken tupleFields_proven
theorem order_reasonable : OrderReasonable := order_weaken order_proven
theorem notIdentity_reasonable : NotIdentityReasonable := notIdentity_weaken notIdentity_proven

private def entry (id : String) (fns : List String) (source summary : String) (p t rp w rt : Lean.Name) : Entry :=
  { id := id, juliaFile := "base/boot.jl", juliaFns := fns, source := "base/boot.jl:" ++ source,
    statement := summary, status := .proven, prop := p, thm := some t, rprop := some rp,
    rweaken := some w, rstatus := .proven, rthm := some rt }

def entries : List Entry := [
  entry "boot-unionall-unused-binder" ["UnionAll"] "373" "A self-binding resolves to its upper bound, and an unused binder leaves a valid body unchanged."
    ``Binder ``binder_proven ``BinderReasonable ``binder_weaken ``binder_reasonable,
  entry "boot-typeapp-deferred-operand-order" ["apply_type_or_typeapp"] "436-467" "A deferred argument forces a left-nested application that preserves every argument's order."
    ``App ``app_proven ``AppReasonable ``app_weaken ``app_reasonable,
  entry "boot-weakref-initial-referent" ["WeakRef()", "WeakRef(v)"] "638-640" "A weak reference initially observes its supplied referent, with nothing as the default."
    ``Weak ``weak_proven ``WeakReasonable ``weak_weaken ``weak_reasonable,
  entry "boot-vecelement-payload-read" ["VecElement(arg::T)"] "645-649" "The vector element has one defined field, containing its input value."
    ``VectorElement ``vectorElement_proven ``VectorElementReasonable ``vectorElement_weaken ``vectorElement_reasonable,
  entry "boot-module-constructor-defaults" ["Module"] "751" "Module construction passes the requested name and import flags, defaulting to anonymous with both flags set."
    ``ModuleDefaults ``moduleDefaults_proven ``ModuleDefaultsReasonable ``moduleDefaults_weaken ``moduleDefaults_reasonable,
  entry "boot-array-tuple-ctor-capacity" ["Array{T}(undef, d)"] "845" "A successful tuple-dimension array constructor has the supplied shape, exact storage length and zero offset. Failure is an argument error in the allocation model."
    ``Alloc ``alloc_proven ``AllocReasonable ``alloc_weaken ``alloc_reasonable,
  entry "boot-array-conversion-rank-and-element" ["Array{T,N} where T", "Array", "Array{T}", "AbstractArray{T}"] "849-854" "Array conversion wrappers preserve rank and choose the source or explicitly requested element type."
    ``Conversions ``conversions_proven ``ConversionsReasonable ``conversions_weaken ``conversions_reasonable,
  entry "boot-symbol-byte-validation" ["_Symbol"] "860-861" "The symbol primitive preserves accepted name bytes and rejects embedded zero and excessive length."
    ``SymbolBytes ``symbolBytes_proven ``SymbolBytesReasonable ``symbolBytes_weaken ``symbolBytes_reasonable,
  entry "boot-doc-hook-replacement-and-scope" ["@doc", "atdoc!"] "941-945,959-960" "Installing a documentation hook changes the next macro call. Escaped results pass through; other results are hygienically wrapped with the source."
    ``Docs ``docs_proven ``DocsReasonable ``docs_weaken ``docs_reasonable,
  entry "boot-core-write-byte-counts" ["unsafe_write(::IO, ::Ptr{UInt8}, ::UInt)", "unsafe_write(::IO, ::Ptr{UInt8}, ::Int)", "write(::IO, ::UInt8)", "write(::IO, ::String)"] "984-994" "Core writes return byte counts, append only to the selected stream and preserve the other stream."
    ``Writes ``writes_proven ``WritesReasonable ``writes_weaken ``writes_reasonable,
  entry "boot-core-stdout-print-order" ["print", "println"] "1005-1006" "Core stdout printing appends the argument bytes in order, with one extra LF for println, and preserves stderr."
    ``Printing ``printing_proven ``PrintingReasonable ``printing_weaken ``printing_reasonable,
  entry "boot-namedtuple-field-order" ["NamedTuple{names}"] "1024-1025" "Construction preserves both field name order and payload order and rejects a mismatch in field counts."
    ``TupleFields ``tupleFields_proven ``TupleFieldsReasonable ``tupleFields_weaken ``tupleFields_reasonable,
  entry "boot-supertype-transitivity" [">:"] "1322" "Reversing subtype to obtain supertype transfers transitivity."
    ``Order ``order_proven ``OrderReasonable ``order_weaken ``order_reasonable,
  entry "boot-nonidentity-symmetry" ["!=="] "1323" "Nonidentity is symmetric when identity is symmetric, and it is false on self-identical inputs."
    ``NotIdentity ``notIdentity_proven ``NotIdentityReasonable ``notIdentity_weaken ``notIdentity_reasonable
]

end JuliaLean.Proofs.base.boot.ExtendedContracts
