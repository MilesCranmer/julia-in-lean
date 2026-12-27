import JuliaLean.src.gf_c

/-!
The dispatch caches of `src/gf.c`: the signature that a call is compiled and cached for, the guard
entries of a widened cache entry, the world range of an entry, and the call-site cache.

A MethodInstance is written as the method's `uid`. Static parameters are an input, since the model of
`subtype.c` does not solve them: `SParam` has the value or the undetermined variable of each one.
Locks, the insertion counter, `jl_method_t.invokes` and code generation are left out.
-/

namespace JuliaLean.C.GfCache

open JuliaLean.C

/-- What `compile_slot` and `jl_compilation_sig` read of a method besides its signature. `noSpecialize`
and `called` are the bit masks of `jl_method_t`; `maxVarargs` is the result of `get_max_varargs`. -/
structure MethodInfo where
  sig : Val
  nargs : Nat
  isva : Bool
  noSpecialize : Nat := 0
  called : Nat := 0
  maxVarargs : Nat := 2
  deriving Repr, Inhabited

/-- An element of `sparam_vals`: a value, or `svec(var, constrained)` when it is undetermined. -/
inductive SParam where
  | value (v : Val)
  | undetermined (var : Val)
  deriving Repr, BEq, Inhabited

/-- `very_general_type`

Julia source: src/gf.c:1165-1168 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static int very_general_type(jl_value_t *t) JL_CANSAFEPOINT
{
    return (t == (jl_value_t*)jl_any_type || jl_types_equal(t, (jl_value_t*)jl_type_type));
}
```
-/
def veryGeneralType' (ops : GfOps) (t : Val) : CM Bool := do
  if t == anyType then return true
  ops.typesEqual t (← mkTypeType)

/-- `slot_type_value`

Julia source: src/gf.c:1174-1181 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static jl_value_t *slot_type_value(jl_value_t *elt JL_PROPAGATES_ROOT) JL_NOTSAFEPOINT
{
    if (elt == (jl_value_t*)jl_typeofbottom_type)
        return jl_bottom_type;
    if (jl_is_some_Type(elt))
        return jl_some_Type_T(elt);
    return NULL;
}
```
-/
def slotTypeValue (elt : Val) : Option Val :=
  if elt == typeofbottomType then some .bottom
  else if elt.isSomeType then some elt.someTypeT
  else none

/-- `is_nested_Type`

Julia source: src/gf.c:1186-1191 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static int is_nested_Type(jl_value_t *elt, int decl_closed) JL_NOTSAFEPOINT
{
    jl_value_t *tval = slot_type_value(elt);
    tval = tval ? slot_type_value(tval) : NULL;
    return tval && (decl_closed || slot_type_value(tval));
}
```
-/
def isNestedType (elt : Val) (declClosed : Bool) : Bool :=
  match (slotTypeValue elt).bind slotTypeValue with
  | some tval => declClosed || (slotTypeValue tval).isSome
  | none => false

/-- `nested_type_widening`

Julia source: src/gf.c:1196-1201 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static jl_value_t *nested_type_widening(jl_value_t *type_i) JL_CANSAFEPOINT
{
    jl_value_t *di = jl_type_intersection(type_i, (jl_value_t*)jl_type_type);
    assert(di != (jl_value_t*)jl_bottom_type);
    return jl_is_kind(di) ? (jl_value_t*)jl_type_type : di;
}
```
-/
def nestedTypeWidening (ops : GfOps) (typeI : Val) : CM Val := do
  let di ← ops.typeIntersection typeI (← mkTypeType)
  if isKind di then mkTypeType else return di

/-- `is_nested_type_widening`

Julia source: src/gf.c:1206-1223 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static int is_nested_type_widening(jl_value_t *elt, jl_value_t *type_i, int decl_closed) JL_CANSAFEPOINT
{
    jl_value_t *di = NULL, *nested = NULL;
    JL_GC_PUSH2(&di, &nested);
    di = jl_type_intersection(type_i, (jl_value_t*)jl_type_type);
    int iswidening = !jl_is_kind(di) && jl_types_equal(di, elt);
    if (iswidening) {
        // `Type{Type{T}} where T`, or `Type{Type{Type{T}}} where T` in a slot with free typevars
        jl_unionall_t *typeT = (jl_unionall_t*)jl_type_type;
        nested = jl_apply_type1((jl_value_t*)jl_type_type, typeT->body);
        if (!decl_closed)
            nested = jl_apply_type1((jl_value_t*)jl_type_type, nested);
        nested = jl_type_unionall(typeT->var, nested);
        iswidening = !jl_has_empty_intersection(di, nested);
    }
    JL_GC_POP();
    return iswidening;
}
```
-/
def isNestedTypeWidening (n : Nat) (T : Types) (ops : GfOps) (elt typeI : Val) (declClosed : Bool) :
    CM Bool := do
  let di ← ops.typeIntersection typeI (← mkTypeType)
  if isKind di || !(← ops.typesEqual di elt) then
    return false
  let typeT ← mkTypeType
  let mut nested ← wrapType n T ops.toOps typeT.uaBody
  if !declClosed then
    nested ← wrapType n T ops.toOps nested
  nested ← typeUnionall n T ops.toOps typeT.uaVar nested
  return !(← ops.hasEmptyIntersection di nested)

/-- `compile_slot`

Julia source: src/gf.c:1232-1389 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static jl_value_t *compile_slot(jl_method_t *definition, size_t i, jl_value_t *decl_i, jl_value_t *type_i,
                                jl_value_t *elt, int vararg_elt, int *compileable) JL_CANSAFEPOINT
{
    // facts about the slot, and about how the method uses the argument in it
    size_t nargs = definition->nargs;
    size_t i_arg = (i < nargs - 1 ? i : nargs - 1);
    int closed = !jl_has_free_typevars(decl_i);
    int vatail = i >= nargs && definition->isva; // past the first slot of the declared vararg
    int nospecialize = i_arg > 0 && i_arg <= sizeof(definition->nospecialize) * 8 &&
                       (definition->nospecialize & (1 << (i_arg - 1)));
    // `called` records only the first 8 arguments (see jl_method_set_source), and not
    // the function itself, so neither `called` nor `uncalled` is known for the others
    int called_known = i_arg > 0 && i_arg <= 8;
    int called = called_known && (definition->called & (1 << (i_arg - 1)));
    int uncalled = called_known && !(definition->called & (1 << (i_arg - 1)));
    jl_value_t *Type = (jl_value_t*)jl_type_type, *Function = (jl_value_t*)jl_function_type;
    jl_value_t *tval = slot_type_value(elt);

    // a slot declared as a kind: that kind, since the match was against the kind (not a
    // `Type`). Either spelling of `Union{}` is its kind.
    if (jl_is_kind(type_i)) {
        if (compileable)
            *compileable = tval ? tval == jl_bottom_type && jl_subtype((jl_value_t*)jl_typeofbottom_type, type_i)
                                : jl_is_kind(elt) && jl_subtype(elt, type_i);
        return type_i;
    }

    // a type value in a closed slot that admits it only through its kind (such as
    // `::Union{DataType,Int}`): the kind, which is simpler to cache than the type, for an
    // exact type value (one with a single kind)
    int kind_only = tval && closed && jl_subtype(jl_typeof(tval), type_i) && !jl_subtype(Type, type_i);
    if (kind_only && (jl_is_typeegal(elt) || tval == jl_bottom_type)) {
        if (compileable)
            *compileable = tval == jl_bottom_type;
        return jl_typeof(tval);
    }

    // check: the equality key `Type{A}` there also admits `==`-equal values of other kinds,
    // such as `Union{Tuple{Int},Tuple{String}}` for `Tuple{Union{Int,String}}`, so it is
    // not compileable
    if (compileable && kind_only) {
        *compileable = 0;
        return NULL;
    }

    // a kind (not from a dispatch tuple): kept where the slot admits it only as a kind,
    // with guard entries for the `Type`s, else widened like `Type`
    if (!tval && jl_is_kind(elt)) {
        int kept = jl_subtype(elt, type_i) && !jl_subtype(Type, type_i);
        if (compileable)
            *compileable = kept;
        if (kept)
            return NULL;
        return nospecialize && closed && !jl_is_kind(decl_i) ? decl_i : Type;
    }

    // a `@nospecialize` argument in a closed slot that is not a kind: the declared type
    // (n.b. it is possible that !(elt <: decl_i), if `elt` was something unusual from
    // intersection, so this may narrow it slightly, still compatibly with the declaration)
    if (nospecialize && closed && !jl_is_kind(decl_i)) {
        if (compileable)
            *compileable = jl_egal(elt, decl_i);
        return decl_i != elt ? decl_i : NULL;
    }

    // check: the equality key `Type{A}` admits all `==`-equal argument values, so it is
    // compileable only where no static parameter can tell them apart (the dispatch key is
    // the egality key `TypeEgal{A}`). `Type{Union{}}` is the other spelling of the
    // dispatch key `typeof(Union{})`.
    if (compileable && jl_is_typeeq(elt) && tval != jl_bottom_type && !closed && !vararg_elt) {
        *compileable = 0;
        return NULL;
    }

    // `Type` itself, in either spelling (specializations are deduplicated by
    // type-equality): kept. Check: it is the widening of an uncalled type value in a
    // general slot, or of a nested `Type{Type{...}}` in a slot that admits every type.
    if (jl_types_equal(elt, Type)) {
        if (compileable)
            *compileable = jl_subtype(Type, type_i) || vatail;
        return NULL;
    }

    // a non-`DataType` subset of `Type` (not from a dispatch tuple): kept if it is the
    // widening of a nested `Type{Type{...}}` (below), else widened to `Type`
    if (!tval && !jl_is_datatype(elt) && jl_subtype(elt, Type)) {
        int widening = !vatail && !(jl_is_typeeq(decl_i) && closed) &&
                       is_nested_type_widening(elt, type_i, closed);
        if (compileable)
            *compileable = widening;
        return widening ? NULL : Type;
    }

    if (tval) {
        /*
          Here's a fairly simple heuristic: if this argument slot's
          declared type is general (Type or Any),
          then don't specialize for every Type that got passed.

          Since every type x has its own type Type{x}, this would be
          excessive specialization for an Any slot.

          This may require guard entries due to other potential matches.
          In particular, TypeConstructors are problematic because they can
          be alternate representations of any type. Extensionally, TC == TC.body,
          but typeof(TC) != typeof(TC.body). This creates an ambiguity:
          Type{TC} is type-equal to Type{TC.body}, yet a slot
          x::TypeConstructor matches the first but not the second, while
          also matching all other TypeConstructors. This means neither
          Type{TC} nor TypeConstructor is more specific.

          But don't apply this heuristic if the argument is called (issue #36783).
        */
        if (closed && very_general_type(type_i) && !called) {
            if (compileable)
                *compileable = 0;
            return Type;
        }
        // the slot is declared as a concrete `Type{X}`, so only one type matches it, and
        // the dispatch key `TypeEgal{A}` is kept
        if (jl_is_typeeq(decl_i) && closed) {
            if (compileable)
                *compileable = 1;
            return NULL;
        }
        /*
          actual argument was Type{...}, we computed its type as
          Type{Type{...}}. we like to avoid unbounded nesting here, so
          compile (and hopefully cache) the signature as Type{T},
          unless something more specific like Type{Type{Int32}} was
          actually declared. this can be determined using a type
          intersection.
        */
        if (is_nested_Type(elt, closed)) {
            if (compileable) {
                *compileable = !vatail && is_nested_type_widening(elt, type_i, closed);
                return NULL; // avoid computing the widening
            }
            return vatail ? Type : nested_type_widening(type_i);
        }
        if (compileable)
            *compileable = 1;
        return NULL;
    }

    // a subtype of `Function` that is not called, in a closed slot that admits every
    // `Function` (Function, Callable, Any, or a Union{Function, T}): `Function`
    if (uncalled && closed && jl_subtype(elt, Function) && jl_subtype(Function, type_i)) {
        if (compileable)
            *compileable = elt == Function;
        return Function;
    }

    // otherwise kept. Check: from a dispatch tuple, so it is concrete.
    if (compileable)
        *compileable = jl_is_concrete_type(elt);
    return NULL;
}
```
-/
def compileSlot (n : Nat) (T : Types) (ops : GfOps) (m : MethodInfo) (i : Nat) (declI typeI elt : Val)
    (varargElt : Bool) : CM (Option Val × CM Bool) := do
  let iArg := if i < m.nargs - 1 then i else m.nargs - 1
  let closed := !declI.hasFreeTypevars
  let vatail := i ≥ m.nargs && m.isva
  let nospecialize := iArg > 0 && iArg ≤ 32 && m.noSpecialize.testBit (iArg - 1)
  let calledKnown := iArg > 0 && iArg ≤ 8
  let called := calledKnown && m.called.testBit (iArg - 1)
  let uncalled := calledKnown && !m.called.testBit (iArg - 1)
  let typeT ← mkTypeType
  let functionT : Val := .datatype "Core.Function" []
  let tval := slotTypeValue elt
  -- a slot declared as a kind
  if isKind typeI then
    return (some typeI, match tval with
      | some t => if t == .bottom then ops.subtype typeofbottomType typeI else pure false
      | none => if isKind elt then ops.subtype elt typeI else pure false)
  -- a type value in a closed slot that admits it only through its kind
  let mut kindOnly := false
  if let some t := tval then
    if closed then
      if ← ops.subtype (typeOf t) typeI then
        kindOnly := !(← ops.subtype typeT typeI)
  if kindOnly && (elt.isTypeegal || tval == some .bottom) then
    return (tval.map typeOf, pure (tval == some .bottom))
  let keyCompileable : Option Bool := if kindOnly then some false else none
  let check (c : CM Bool) : CM Bool := match keyCompileable with
    | some b => pure b
    | none => c
  -- a kind
  if tval.isNone && isKind elt then
    let kept ← do
      if ← ops.subtype elt typeI then pure !(← ops.subtype typeT typeI) else pure false
    if kept then
      return (none, check (pure true))
    return (some (if nospecialize && closed && !isKind declI then declI else typeT), check (pure false))
  -- a `@nospecialize` argument in a closed slot that is not a kind: the declared type
  if nospecialize && closed && !isKind declI then
    return (if declI != elt then some declI else none, check (egal n T elt declI))
  -- the equality key `Type{A}` in a slot with static parameters is not compileable
  let eqKey := elt.isTypeeq && tval != some .bottom && !closed && !varargElt
  let check (c : CM Bool) : CM Bool := check (if eqKey then pure false else c)
  -- `Type` itself
  if ← ops.typesEqual elt typeT then
    return (none, check (do if ← ops.subtype typeT typeI then pure true else pure vatail))
  -- a non-`DataType` subset of `Type`
  if tval.isNone && !elt.isDatatype then
    if ← ops.subtype elt typeT then
      let widening ←
        if !vatail && !(declI.isTypeeq && closed) then isNestedTypeWidening n T ops elt typeI closed
        else pure false
      return (if widening then none else some typeT, check (pure widening))
  if tval.isSome then
    if closed && !called then
      if ← veryGeneralType' ops typeI then
        return (some typeT, check (pure false))
    if declI.isTypeeq && closed then
      return (none, check (pure true))
    if isNestedType elt closed then
      let target ← if vatail then pure typeT else nestedTypeWidening ops typeI
      return (some target, check (if vatail then pure false else isNestedTypeWidening n T ops elt typeI closed))
    return (none, check (pure true))
  -- a subtype of `Function` that is not called
  if uncalled && closed then
    if ← ops.subtype elt functionT then
      if ← ops.subtype functionT typeI then
        return (some functionT, check (pure (elt == functionT)))
  return (none, check (isConcreteType T elt))

/-- `inst_varargp_in_env`

Julia source: src/gf.c:1421-1463 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static jl_value_t *inst_varargp_in_env(jl_value_t *decl, jl_svec_t *sparams) JL_CANSAFEPOINT
{
    jl_value_t *unw = jl_unwrap_unionall(decl);
    jl_value_t *vm = jl_tparam(unw, jl_nparams(unw) - 1);
    assert(jl_is_vararg(vm));
    int nsp = jl_svec_len(sparams);
    if (nsp > 0 && jl_has_free_typevars(vm)) {
        jl_value_t *Nroot = NULL;
        JL_GC_PUSH2(&vm, &Nroot);
        assert(jl_subtype_env_size(decl) == nsp);
        vm = jl_instantiate_type_in_env(vm, (jl_unionall_t*)decl, jl_svec_data(sparams));
        assert(jl_is_vararg(vm));
        // rewrap_unionall(lastdeclt, sparams) if any sparams isa TypeVar
        // for example, `Tuple{Vararg{Union{Nothing,Int,Val{T}}}} where T`
        // and the user called it with `Tuple{Vararg{Union{Nothing,Int},N}}`, then T is unbound
        jl_value_t **sp = jl_svec_data(sparams);
        while (jl_is_unionall(decl)) {
            jl_tvar_t *v = NULL;
            if (jl_is_svec(*sp))
                v = (jl_tvar_t*)jl_svecref(*sp, 0);
            if (v && jl_is_typevar(v)) {
                // must unwrap and re-wrap Vararg object explicitly here since jl_type_unionall handles it differently
                jl_value_t *T = ((jl_vararg_t*)vm)->T;
                Nroot = ((jl_vararg_t*)vm)->N;
                int T_has_tv = T && jl_has_typevar(T, v);
                // n.b. JL_VARARG_UNBOUND check means this should be false
                int N_has_tv = Nroot && jl_has_typevar(Nroot, v);
                assert(!N_has_tv || Nroot == (jl_value_t*)v);
                vm = T_has_tv ? jl_type_unionall(v, T) : T;
                if (N_has_tv)
                    Nroot = NULL;
                vm = (jl_value_t*)jl_wrap_vararg(vm, Nroot, 1, 0); // this cannot throw for these inputs
                Nroot = NULL;
            }
            sp++;
            decl = ((jl_unionall_t*)decl)->body;
            nsp--;
        }
        assert(nsp == 0);
        JL_GC_POP();
    }
    return vm;
}
```
-/
def instVarargpInEnv (n : Nat) (T : Types) (ops : GfOps) (decl : Val) (sparams : List SParam) :
    CM Val := do
  let unw := decl.unwrapUnionall
  let vm := unw.params[unw.nparams - 1]!
  if sparams.isEmpty || !vm.hasFreeTypevars then
    return vm
  -- `jl_instantiate_type_in_env`: an undetermined parameter stands for its variable
  let mut env : InstEnv := []
  let mut ub := decl
  for sp in sparams do
    let v := match sp with | .value v => v | .undetermined var => var
    env := (ub.uaVar.tvId.getD 0, v) :: env
    ub := ub.uaBody
  let some vm' ← instTypeW n T ops.toOps vm env true 0 | throw "unreachable: NULL with nothrow 0"
  let mut vm := vm'
  for sp in sparams do
    if let .undetermined v := sp then
      let T₀ := vm.varargT?
      let N := vm.varargN?
      let hasT := (T₀.map (·.hasTypevar v)).getD false
      let hasN := (N.map (·.hasTypevar v)).getD false
      let T₁ ← match T₀ with
        | some t => if hasT then some <$> typeUnionall n T ops.toOps v t else pure (some t)
        | none => pure none
      let some vm' ← wrapVararg n T ops.toOps T₁ (if hasN then none else N) true 0
        | throw "unreachable: NULL with nothrow 0"
      vm := vm'
  return vm

/-- `jl_compilation_sig`

Julia source: src/gf.c:1471-1596 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static void jl_compilation_sig(
    jl_tupletype_t *const tt, // the original tupletype of the call (or DataType from precompile)
    jl_svec_t *sparams,
    jl_method_t *definition,
    intptr_t max_varargs,
    // output:
    jl_svec_t **const newparams JL_REQUIRE_ROOTED_SLOT) JL_CANSAFEPOINT
{
    assert(jl_is_tuple_type(tt));
    jl_value_t *decl = definition->sig;
    size_t nargs = definition->nargs; // == jl_nparams(jl_unwrap_unionall(decl));
    size_t nspec = max_varargs + nargs;

    if (definition->generator) {
        // staged functions aren't optimized
        // so assume the caller was intelligent about calling us
        return;
    }

    if (jl_is_builtinfunc(definition)) {
        assert(jl_is_datatype(decl));
        *newparams = ((jl_datatype_t*)decl)->parameters; // handle builtin methods
        return;
    }

    // some early sanity checks
    size_t i, np = jl_nparams(tt);
    switch (jl_va_tuple_kind((jl_datatype_t*)decl)) {
    case JL_VARARG_NONE:
        if (jl_is_va_tuple(tt))
            // odd
            return;
        if (np != nargs)
            // there are not enough input parameters to make this into a compilation sig
            return;
        break;
    case JL_VARARG_INT:
    case JL_VARARG_BOUND:
        if (jl_is_va_tuple(tt))
            // the length needed is not known, but required for compilation
            return;
        if (np < nargs - 1)
            // there are not enough input parameters to make this into a compilation sig
            return;
        break;
    case JL_VARARG_UNBOUND:
        if (np < nspec && jl_is_va_tuple(tt))
            // there are insufficient given parameters for jl_isa_compileable_sig now to like this type
            // (there were probably fewer methods defined when we first selected this signature, or
            //  the max varargs limit was not reached indicating the type is already fully-specialized)
            return;
        break;
    }

    jl_value_t *type_i = NULL, *target = NULL;
    JL_GC_PUSH2(&type_i, &target);
    for (i = 0; i < np; i++) {
        jl_value_t *elt = jl_tparam(tt, i);
        if (jl_is_vararg(elt))
            elt = jl_unwrap_vararg(elt);
        jl_value_t *decl_i = jl_nth_slot_type(decl, i);
        type_i = jl_rewrap_unionall(decl_i, decl);
        target = compile_slot(definition, i, decl_i, type_i, elt, 0, NULL);
        if (target) {
            if (!*newparams) *newparams = jl_svec_copy(tt->parameters);
            jl_svecset(*newparams, i, target);
        }
    }

    // for varargs methods, only specialize up to max_args.
    // in general, here we want to find the biggest type that's not a
    // supertype of any other method signatures. so far we are conservative
    // and the types we find should be bigger.
    if (np >= nspec && jl_va_tuple_kind((jl_datatype_t*)decl) == JL_VARARG_UNBOUND) {
        if (!*newparams) *newparams = tt->parameters;
        if (max_varargs > 0 && nspec >= 2) {
            type_i = jl_svecref(*newparams, nspec - 2);
        }
        else {
            // If max varargs is zero, always specialize to (Any...) since
            // there is no preceding parameter to use for `type_i`
            type_i = jl_bottom_type;
        }
        // if all subsequent arguments are subtypes of type_i, specialize
        // on that instead of decl. for example, if decl is
        // (Any...)
        // and type is
        // (Symbol, Symbol, Symbol)
        // then specialize as (Symbol...), but if type is
        // (Symbol, Int32, Expr)
        // then specialize as (Any...)
        size_t j = nspec - 1;
        int all_are_subtypes = 1;
        for (; j < jl_svec_len(*newparams); j++) {
            jl_value_t *paramj = jl_svecref(*newparams, j);
            if (jl_is_vararg(paramj))
                paramj = jl_unwrap_vararg(paramj);
            if (!jl_subtype(paramj, type_i)) {
                all_are_subtypes = 0;
                break;
            }
        }
        if (all_are_subtypes && is_nested_Type(type_i, 1)) {
            // avoid Vararg{Type{Type{...}}}: limit it to `Vararg{Type}` only if the
            // declared tail admits that, else to the declared tail (such as `Type{T}...`
            // with `T` fixed by the prefix), which is what renormalizing it would give
            type_i = inst_varargp_in_env(decl, sparams);
            if (jl_subtype((jl_value_t*)jl_type_type, jl_unwrap_vararg(type_i)))
                type_i = (jl_value_t*)jl_wrap_vararg((jl_value_t*)jl_type_type, (jl_value_t*)NULL, 1, 0); // this cannot throw for these inputs
        }
        else if (all_are_subtypes) {
            type_i = (jl_value_t*)jl_wrap_vararg(type_i, (jl_value_t*)NULL, 1, 0); // this cannot throw for these inputs
        }
        else {
            type_i = inst_varargp_in_env(decl, sparams);
        }
        jl_svec_t *limited = jl_alloc_svec(nspec);
        size_t i;
        for (i = 0; i < nspec - 1; i++) {
            jl_svecset(limited, i, jl_svecref(*newparams, i));
        }
        jl_svecset(limited, i, type_i);
        *newparams = limited;
    }
    JL_GC_POP();
}
```
-/
def jlCompilationSig (n : Nat) (T : Types) (ops : GfOps) (tt : List Val) (sparams : List SParam)
    (m : MethodInfo) : CM (Option (List Val)) := do
  let decl := m.sig
  let nargs := m.nargs
  let nspec := m.maxVarargs + nargs
  let np := tt.length
  let ttva := (tt.getLast?.map Val.isVararg).getD false
  let kind := ((decl.unwrapUnionall.params.getLast?).map Val.varargKind).getD .none
  -- some early sanity checks
  match kind with
  | .none => if ttva || np != nargs then return none
  | .int | .bound => if ttva || np < nargs - 1 then return none
  | .unbound => if np < nspec && ttva then return none
  let mut params := tt
  let mut changed := false
  for i in [0:np] do
    let elt := tt[i]!
    let elt := if elt.isVararg then elt.unwrapVararg else elt
    let declI := jlNthSlotType decl i
    let typeI := rewrapUnionall declI decl
    if let some target := (← compileSlot n T ops m i declI typeI elt false).1 then
      params := params.set i target
      changed := true
  -- for varargs methods, only specialize up to max_args
  if np ≥ nspec && kind == .unbound then
    let mut typeI := if m.maxVarargs > 0 && nspec ≥ 2 then params[nspec - 2]! else .bottom
    let mut allAreSubtypes := true
    for paramj in params.drop (nspec - 1) do
      let paramj := if paramj.isVararg then paramj.unwrapVararg else paramj
      if !(← ops.subtype paramj typeI) then
        allAreSubtypes := false
        break
    if allAreSubtypes && isNestedType typeI true then
      typeI ← instVarargpInEnv n T ops decl sparams
      let typeT ← mkTypeType
      if ← ops.subtype typeT typeI.unwrapVararg then
        typeI := .vararg (some typeT) none
    else if allAreSubtypes then
      let some v ← wrapVararg n T ops.toOps (some typeI) none true 0
        | throw "unreachable: NULL with nothrow 0"
      typeI := v
    else
      typeI ← instVarargpInEnv n T ops decl sparams
    return some (params.take (nspec - 1) ++ [typeI])
  return if changed then some params else none

/-- `jl_isa_compileable_sig`

Julia source: src/gf.c:1599-1685 @ 66a914b83c971861d1ff169732955a965a517586
```julia
JL_DLLEXPORT int jl_isa_compileable_sig(
    jl_tupletype_t *type,
    jl_svec_t *sparams,
    jl_method_t *definition)
{
    jl_value_t *decl = definition->sig;

    if (!jl_is_datatype(type) || jl_has_free_typevars((jl_value_t*)type)) {
        return 0;
    }
    if (jl_is_builtinfunc(definition))
        return jl_egal((jl_value_t*)type, definition->sig); // handle builtin methods

    size_t i, np = jl_nparams(type);
    size_t nargs = definition->nargs; // == jl_nparams(jl_unwrap_unionall(decl));
    if (np == 0)
        return nargs == 0;

    if (definition->generator) {
        // staged functions aren't optimized
        // so assume the caller was intelligent about calling us
        return (definition->isva ? np >= nargs - 1 : np == nargs) && type->isdispatchtuple;
    }

    // for varargs methods, only specialize up to max_args (>= nargs + 1).
    // in general, here we want to find the biggest type that's not a
    // supertype of any other method signatures. so far we are conservative
    // and the types we find should be bigger.
    if (definition->isva) {
        unsigned nspec_min = nargs + 1; // min number of arg values (including tail vararg)
        unsigned nspec_max = INT32_MAX; // max number of arg values (including tail vararg)
        // try to refine estimate of min and max
        uint8_t heuristic_used = 0;
        nspec_max = nspec_min = nargs + get_max_varargs(definition, &heuristic_used);
        if (heuristic_used)
            nspec_max = INT32_MAX; // new methods may be added, increasing nspec_min later
        int isunbound = (jl_va_tuple_kind((jl_datatype_t*)decl) == JL_VARARG_UNBOUND);
        if (jl_is_vararg(jl_tparam(type, np - 1))) {
            if (!isunbound || np < nspec_min || np > nspec_max)
                return 0;
        }
        else {
            if (np < nargs - 1 || (isunbound && np >= nspec_max))
                return 0;
        }
    }
    else if (np != nargs || jl_is_vararg(jl_tparam(type, np - 1))) {
        return 0;
    }

    jl_value_t *type_i = NULL;
    JL_GC_PUSH1(&type_i);
    for (i = 0; i < np; i++) {
        jl_value_t *elt = jl_tparam(type, i);
        int vararg_elt = jl_is_vararg(elt);
        if (vararg_elt) {
            type_i = inst_varargp_in_env(decl, sparams);
            if (jl_has_free_typevars(type_i)) {
                JL_GC_POP();
                return 0; // something went badly wrong?
            }
            if (jl_egal(elt, type_i))
                continue; // elt could be chosen by inst_varargp_in_env for these sparams
            elt = jl_unwrap_vararg(elt);
            if (is_nested_Type(elt, 1)) {
                JL_GC_POP();
                return 0; // elt would be set equal to jl_type_type instead
            }
            if (!jl_subtype(elt, jl_unwrap_vararg(type_i))) {
                JL_GC_POP();
                return 0; // the tail would be limited to the declared one instead
            }
            // else, elt also needs to meet the usual rules
        }

        jl_value_t *decl_i = jl_nth_slot_type(decl, i);
        type_i = jl_rewrap_unionall(decl_i, decl);
        int compileable;
        compile_slot(definition, i, decl_i, type_i, elt, vararg_elt, &compileable);
        if (!compileable) {
            JL_GC_POP();
            return 0;
        }
    }
    JL_GC_POP();
    return 1;
}
```
-/
def jlIsaCompileableSig (n : Nat) (T : Types) (ops : GfOps) (type : Val) (sparams : List SParam)
    (m : MethodInfo) (heuristic : Bool) : CM Bool := do
  let decl := m.sig
  if !type.isDatatype || type.hasFreeTypevars then
    return false
  let np := type.nparams
  if np == 0 then
    return m.nargs == 0
  let lastva := type.params[np - 1]!.isVararg
  if m.isva then
    let nspecMin := m.nargs + m.maxVarargs
    let nspecMax := if heuristic then 2147483647 else nspecMin
    let isunbound := ((decl.unwrapUnionall.params.getLast?).map Val.varargKind).getD .none == .unbound
    if lastva then
      if !isunbound || np < nspecMin || np > nspecMax then return false
    else if np < m.nargs - 1 || (isunbound && np ≥ nspecMax) then return false
  else if np != m.nargs || lastva then
    return false
  for i in [0:np] do
    let mut elt := type.params[i]!
    let varargElt := elt.isVararg
    if varargElt then
      let typeI ← instVarargpInEnv n T ops decl sparams
      if typeI.hasFreeTypevars then return false
      if ← egal n T elt typeI then continue
      elt := elt.unwrapVararg
      if isNestedType elt true then return false
      if !(← ops.subtype elt typeI.unwrapVararg) then return false
    let declI := jlNthSlotType decl i
    let typeI := rewrapUnionall declI decl
    if !(← (← compileSlot n T ops m i declI typeI elt varargElt).2) then
      return false
  return true

/-- The dispatch cache with the method table that it belongs to. `origOnly` holds the signatures of the
MethodInstances with `cache_with_orig` set, with their method. -/
structure Cache where
  mt : MethodTable := {}
  cache : Typemap := .entries []
  /-- `jl_cachearg_offset()`, or a later slot when the cache holds one function only. -/
  offs : Nat := 0
  origOnly : List (Nat × Val) := []
  deriving Repr, Inhabited

/-- `mt_find_cache_entry`

Julia source: src/gf.c:1687-1699 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static jl_typemap_entry_t *mt_find_cache_entry(_Atomic(jl_typemap_t*) *cache JL_PROPAGATES_ROOT, jl_datatype_t *tt, size_t world, int offs) JL_CANSAFEPOINT
{
    struct jl_typemap_assoc search = {(jl_value_t*)tt, world, NULL};
    assert(cache);
    // the lookup can reach a safepoint, and another thread may replace the
    // cache (via Base.drop_all_caches) when the caller doesn't hold the
    // method cache's writelock, so keep the root rooted
    jl_typemap_t *root = jl_atomic_load_relaxed(cache);
    JL_GC_PUSH1(&root);
    jl_typemap_entry_t *entry = jl_typemap_assoc_by_type(root, &search, offs, /*subtype*/1);
    JL_GC_POP();
    return entry;
}
```
-/
def mtFindCacheEntry (n : Nat) (T : Types) (ops : GfOps) (c : Cache) (tt : Val) (world : Nat) :
    CM (Option TypemapEntry) := do
  return (← jlTypemapAssocByType n T ops c.cache { types := tt, world } c.offs true).1

/-- `max_world` of the entry that `cache_insert` makes, when the world counter is `currentWorld` and
has moved to `later` by the time `world_counter_lock` is taken. -/
def cacheEntryMaxWorld (maxValid currentWorld later : Nat) : Nat :=
  if maxValid == worldMax && later == currentWorld then worldMax
  else min maxValid currentWorld

/-- `cache_insert`

Julia source: src/gf.c:1706-1753 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static void cache_insert(
        jl_methcache_t *mc, _Atomic(jl_typemap_t*) *cache, jl_value_t *parent JL_PROPAGATES_ROOT,
        jl_method_t *definition,
        size_t min_valid, size_t max_valid, size_t current_world,
        jl_tupletype_t *cachett,
        jl_svec_t *guardsigs,
        jl_method_instance_t *newmeth,
        int offs) JL_CANSAFEPOINT
{
    // exact-dispatch lookups (`jl_typemap_entry_assoc_exact`) require datatype sigs
    assert(jl_is_datatype(cachett));
    int unconstrained_max = max_valid == ~(size_t)0;
    if (max_valid > current_world)
        max_valid = current_world;
    jl_typemap_entry_t *newentry = NULL;
    JL_GC_PUSH1(&newentry);
    newentry = jl_typemap_alloc(cachett, guardsigs, (jl_value_t*)newmeth, min_valid, max_valid);
    jl_typemap_insert(cache, parent, newentry, offs);
    if (mc) {
        jl_method_cache_inserted();
        JL_UNLOCK(&mc->writelock); // before acquiring world_counter_lock

        // Only set METHOD_SIG_LATEST_ONLY on method instance if the method-level fact
        // (an empty interference set) does not already cover it, no guards are required,
        // and min_valid == primary_world
        int should_set_dispatch_status = jl_atomic_load_relaxed(&definition->interferences)->length != 0 &&
            (jl_value_t*)cachett == newmeth->specTypes && jl_svec_len(guardsigs) == 0 &&
            min_valid == jl_atomic_load_relaxed(&definition->primary_world) &&
            !(jl_atomic_load_relaxed(&newmeth->dispatch_status) & METHOD_SIG_LATEST_ONLY);

        // Combined trylock for both dispatch_status setting and max_world restoration
        if ((should_set_dispatch_status || unconstrained_max) &&
            jl_atomic_load_relaxed(&jl_world_counter) == current_world) {
            JL_LOCK(&world_counter_lock);
            if (jl_atomic_load_relaxed(&jl_world_counter) == current_world) {
                if (should_set_dispatch_status) {
                    jl_atomic_store_relaxed(&newmeth->dispatch_status, METHOD_SIG_LATEST_ONLY);
                }
                if (unconstrained_max) {
                    jl_atomic_store_relaxed(&newentry->max_world, ~(size_t)0);
                }
            }
            JL_UNLOCK(&world_counter_lock);
        }
    }

    JL_GC_POP();
}
```
-/
def cacheInsert (n : Nat) (T : Types) (ops : GfOps) (c : Cache) (minValid maxValid : Nat) (cachett : Val)
    (guardsigs : List Val) (newmeth : Nat) : CM Cache := do
  let cur := c.mt.worldCounter
  let entry ← jlTypemapAlloc T cachett guardsigs newmeth minValid (cacheEntryMaxWorld maxValid cur cur)
  return { c with cache := ← jlTypemapInsert n T ops c.cache entry c.offs }

/-- `MAX_UNSPECIALIZED_CONFLICTS` (`src/gf.c:4`). -/
def maxUnspecializedConflicts : Nat := 32

/-- The loop of `recache_method` over the methods that match the compilation signature
(`src/gf.c:1901-1931`): the guard signatures, or `none` for `cache_with_orig = 1`. -/
def guardLoop (ops : GfOps) (definition : Method) : List MethodMatch → List Val → CM (Option (List Val))
  | [], guards => return some guards
  | matc :: rest, guards => do
    if matc.method.uid == definition.uid || methodMorespecificRecorded definition matc.method then
      guardLoop ops definition rest guards
    else if matc.fullyCovers then
      return none
    else
      let guard := if ← ops.subtype matc.specTypes matc.method.sig then matc.specTypes else matc.method.sig
      if !guard.isDatatype || guards.length > maxUnspecializedConflicts then
        return none
      guardLoop ops definition rest (guards ++ [guard])

/-- `recache_method`

Julia source: src/gf.c:1818-1962 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static void recache_method(
        jl_methtable_t *mt, jl_methcache_t *mc, _Atomic(jl_typemap_t*) *cache, jl_value_t *parent JL_PROPAGATES_ROOT,
        jl_tupletype_t *tt, // the original tupletype of the signature
        jl_method_t *definition,
        size_t world, size_t min_valid, size_t max_valid, size_t current_world,
        jl_svec_t *sparams,
        jl_method_instance_t *newmeth,
        jl_value_t *compilationsig) JL_CANSAFEPOINT
{
    // caller must hold the parent->writelock, which this releases
    assert(jl_egal((jl_value_t*)sparams, (jl_value_t*)newmeth->sparam_vals));
    int8_t offs = mc ? jl_cachearg_offset() : 1;
    // check each cache this might be present in, and update it there
    // TODO: should/how do we check min/max valid on the previous entry before updating to newmeth?
    int orig_in_cache = 0;
    { // scope block
        struct jl_typemap_assoc search = {tt ? (jl_value_t*)tt : compilationsig, world, NULL};
        assert(cache);
        jl_typemap_entry_t *entry = jl_typemap_assoc_by_type(jl_atomic_load_relaxed(cache), &search, offs, /*subtype*/1);
        if (entry) {
            // an existing entry already covers this signature, so don't add another;
            // retarget it only if `newmeth` can serve all of it
            int retarget = typemap_entry_linfo(entry)->def.method == definition &&
                jl_subtype((jl_value_t*)entry->sig, (jl_value_t*)newmeth->specTypes);
            if (retarget)
                jl_gc_write_atomic(entry, *(_Atomic(jl_method_instance_t*)*)&entry->func.linfo,
                       jl_method_instance_t, newmeth, release);
            if (!retarget || jl_subtype(compilationsig, (jl_value_t*)entry->sig)) {
                if (mc) JL_UNLOCK(&mc->writelock);
                return; // cache entry already sufficient
            }
            orig_in_cache = 1;
            // `entry` serves `tt` alone, which may have hidden one for `compilationsig`
            struct jl_typemap_assoc search2 = {compilationsig, world, NULL};
            if (jl_typemap_assoc_by_type(jl_atomic_load_relaxed(cache), &search2, offs, /*subtype*/1)) {
                if (mc) JL_UNLOCK(&mc->writelock);
                return; // cache entry already sufficient
            }
        }
    }

    // cache it generically too, if valid
    int cache_with_orig = newmeth->cache_with_orig;
    if (!cache_with_orig && !jl_subtype(compilationsig, (jl_value_t*)definition->sig))
        // TODO: use (compilationsig = definition->sig; cache_with_orig = jl_is_unionall(definition->sig);) here instead?
        cache_with_orig = 1;
    if (!cache_with_orig && (!jl_is_datatype(compilationsig) || ((jl_datatype_t*)compilationsig)->hasfreetypevars))
        // a UnionAll or free-typevar signature (e.g. the specTypes of a sig-widened
        // MethodInstance) can never serve as an exact-dispatch cache key
        cache_with_orig = 1;
    if (cache_with_orig && (orig_in_cache || tt == NULL)) {
        if (mc) JL_UNLOCK(&mc->writelock);
        return; // the entry for `tt` alone is sufficient (or no orig tt to cache with)
    }

    jl_value_t *matches = NULL;
    jl_svec_t *guardsigs = jl_emptysvec;
    JL_GC_PUSH2(&matches, &guardsigs);

    // Now there may be a problem: the widened signature is more general
    // than just the given arguments, so it might conflict with another
    // definition that does not have cache instances yet. To fix this, we
    // may insert guard cache entries for all intersections of this
    // signature and definitions. Those guard entries will supersede this
    // one in conflicted cases, alerting us that there should actually be a
    // cache miss. Alternatively, we may use the original signature in the
    // cache, but use this return for compilation.
    //
    // In most cases `!jl_isa_compileable_sig(tt, sparams, definition)`,
    // although for some cases, (notably Varargs)
    // we might choose a replacement type that's preferable but not strictly better
    // an invoke cache holds only `definition`, so it needs no guards
    jl_value_t *cachett = cache_with_orig || mt ? (jl_value_t*)tt : compilationsig;
    if (!cache_with_orig && mt) {
        // now examine what will happen if we chose to use this sig in the cache
        size_t min_valid2 = 1;
        size_t max_valid2 = ~(size_t)0;
        // TODO: check if inferences is empty, before doing the filtered lookup
        matches = ml_matches(mt, mc, (jl_tupletype_t*)compilationsig, MAX_UNSPECIALIZED_CONFLICTS, 1, 1, world, 0, &min_valid2, &max_valid2, NULL);
        int guards = 0;
        if (matches == jl_nothing) {
            cache_with_orig = 1;
        }
        else {
            size_t i, l = jl_array_nrows(matches);
            for (i = 0; i < l; i++) {
                jl_method_match_t *matc = (jl_method_match_t*)jl_array_ptr_ref(matches, i);
                // `definition` covers all of `compilationsig`, so it beats any method it is more specific than
                if (matc->method == definition || method_morespecific_recorded(definition, matc->method))
                    continue;
                if (matc->fully_covers) {
                    // another method covers all of `compilationsig`, so only `tt` can dispatch to `definition`
                    cache_with_orig = 1;
                    break;
                }
                // `typeintersect` may be conservative (notably with diagonal type vars), and
                // a guard wider than the method could block calls that dispatch to
                // `definition` (even `tt`), so then guard with the method's own signature
                jl_value_t *guard = (jl_value_t*)matc->spec_types;
                if (!jl_subtype(guard, matc->method->sig))
                    guard = matc->method->sig;
                if (!jl_is_datatype(guard) || guards > MAX_UNSPECIALIZED_CONFLICTS) {
                    // a guard with type vars would cost a full subtype check on every
                    // lookup, so cache each signature individually instead (the
                    // overlapping definitions are better fixed by their author)
                    //
                    // also bail if this requires too many guard entries
                    cache_with_orig = 1;
                    break;
                }
                // collect the guards at the front
                jl_array_ptr_set(matches, guards, guard);
                guards++;
            }
        }
        if (!cache_with_orig && guards > 0) {
            // use guard entries as placeholders to prevent this cached method
            // from matching when another more specific definition also exists
            size_t i;
            guardsigs = jl_alloc_svec(guards);
            for (i = 0; i < guards; i++)
                jl_svecset(guardsigs, i, jl_array_ptr_ref(matches, i));
        }
        if (!cache_with_orig) {
            // determined above that there's no ambiguity in also using compilationsig as the cacheablesig
            min_valid = min_valid2;
            max_valid = max_valid2;
            cachett = compilationsig;
        }
        else {
            // do not revisit this decision
            newmeth->cache_with_orig = 1;
            if (orig_in_cache || tt == NULL) {
                if (mc) JL_UNLOCK(&mc->writelock);
                JL_GC_POP();
                return; // the entry for `tt` alone is sufficient (or no orig tt to cache with)
            }
        }
    }

    cache_insert(mc, cache, parent, definition, min_valid, max_valid, current_world, (jl_tupletype_t*)cachett,
        guardsigs, newmeth, offs);
    JL_GC_POP();
    return;
}
```
-/
def recacheMethod (n : Nat) (T : Types) (ops : GfOps) (c : Cache) (tt : Val) (definition : Nat)
    (world minValid maxValid : Nat) (newSpec compilationsig : Val) : CM Cache := do
  let definition := c.mt.methods[definition]!
  let mut origInCache := false
  if let some entry ← mtFindCacheEntry n T ops c tt world then
    -- an existing entry already covers this signature, so don't add another
    let retarget ← if entry.func == definition.uid then ops.subtype entry.sig newSpec else pure false
    if !retarget then return c
    if ← ops.subtype compilationsig entry.sig then return c
    origInCache := true
    if (← mtFindCacheEntry n T ops c compilationsig world).isSome then return c
  let mut cacheWithOrig := c.origOnly.any fun (m, s) => m == definition.uid && s == newSpec
  if !cacheWithOrig then
    if !(← ops.subtype compilationsig definition.sig) then cacheWithOrig := true
  if !cacheWithOrig && (!compilationsig.isDatatype || compilationsig.dtHasFreeTypevars) then
    cacheWithOrig := true
  if cacheWithOrig && origInCache then return c
  let mut c := c
  if !cacheWithOrig then
    let (matches?, minValid2, maxValid2, _) ← mlMatches n T ops c.mt compilationsig
      maxUnspecializedConflicts true true world 1 worldMax false
    let guards? ← match matches? with
      | none => pure none
      | some ms => guardLoop ops definition ms []
    match guards? with
    | some guards =>
      return ← cacheInsert n T ops c minValid2 maxValid2 compilationsig guards definition.uid
    | none =>
      -- do not revisit this decision
      c := { c with origOnly := (definition.uid, newSpec) :: c.origOnly }
      if origInCache then return c
  cacheInsert n T ops c minValid maxValid tt [] definition.uid

/-- Whether `need_copy_to_mi_cache` (`src/gf.c:1809-1814`) lets one MethodInstance serve a call with
static parameters `sparams`. `jl_recache_method_by_type` also asks for `allDetermined`. -/
def sharesSparams (n : Nat) (T : Types) (sparams newSparams : List SParam) : CM Bool := do
  if sparams.length != newSparams.length then return false
  for (a, b) in sparams.zip newSparams do
    match a, b with
    | .value a, .value b => if !(← egal n T a b) then return false
    | .undetermined a, .undetermined b => if a != b then return false
    | _, _ => return false
  return true

def allDetermined (sparams : List SParam) : Bool :=
  sparams.all fun | .value _ => true | .undetermined _ => false

/-- `jl_mt_assoc_by_type`

Julia source: src/gf.c:2097-2134 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static jl_method_instance_t *jl_mt_assoc_by_type(
    jl_methtable_t *mt, jl_methcache_t *mc JL_PROPAGATES_ROOT, jl_datatype_t *tt, size_t world) JL_CANSAFEPOINT
{
    size_t cache_insert_generation = jl_method_cache_insert_generation_load();
    jl_typemap_entry_t *entry = mt_find_cache_entry(&mc->cache, tt, world, jl_cachearg_offset());
    if (entry)
        return typemap_entry_linfo(entry);
    assert(tt->isdispatchtuple || tt->hasfreetypevars);
    JL_TIMING(METHOD_LOOKUP_SLOW, METHOD_LOOKUP_SLOW);
    jl_method_match_t *matc = NULL;
    JL_LOCK(&mc->writelock);
    jl_method_instance_t *mi = NULL;
    // No need to re-check if no method cache insertion happened since the
    // lock-free probe above.
    int tt_known_absent = jl_method_cache_insert_generation_load() == cache_insert_generation;
    if (!tt_known_absent) {
        entry = mt_find_cache_entry(&mc->cache, tt, world, jl_cachearg_offset());
        if (entry)
            mi = typemap_entry_linfo(entry);
    }
    if (!mi) {
        size_t current_world = jl_atomic_load_acquire(&jl_world_counter);
        size_t min_valid = 0;
        size_t max_valid = ~(size_t)0;
        matc = _gf_invoke_lookup((jl_value_t*)tt, mt, world, 0, &min_valid, &max_valid);
        if (matc) {
            JL_GC_PUSH1(&matc);
            jl_method_t *m = matc->method;
            jl_svec_t *env = matc->sparams;
            // TODO: get mi from jl_specializations_get_linfo?
            mi = cache_result(mt, mc, &mc->cache, (jl_value_t*)mc, tt, m, world, min_valid, max_valid, current_world, env, tt_known_absent);
            JL_GC_POP();
            return mi;
        }
    }
    JL_UNLOCK(&mc->writelock);
    return mi;
}
```
-/
def jlMtAssocByType (n : Nat) (T : Types) (ops : GfOps) (c : Cache) (tt : Val) (world : Nat) :
    CM (Option Nat × Cache) := do
  if let some entry ← mtFindCacheEntry n T ops c tt world then
    return (some entry.func, c)
  let (matc?, minValid, maxValid) ← jlGfInvokeLookupWorlds n T ops tt c.mt world 0 worldMax
  let some matc := matc? | return (none, c)
  -- `cache_result`
  return (some matc.method.uid, ← cacheInsert n T ops c minValid maxValid tt [] matc.method.uid)

/-- `disable_mt_cache`

Julia source: src/gf.c:2983-2992 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static int disable_mt_cache(jl_typemap_entry_t *oldentry, void *closure0)
{
    struct disable_mt_env *env = (struct disable_mt_env*)closure0;
    if (jl_atomic_load_relaxed(&oldentry->max_world) < ~(size_t)0)
        return 1;
    jl_method_t *m = oldentry->func.linfo->def.method;
    if (m == env->replaced)
        jl_atomic_store_relaxed(&oldentry->max_world, env->max_world);
    return 1;
}
```
-/
def disableMtCache (replaced maxWorld : Nat) (e : TypemapEntry) : TypemapEntry :=
  if e.maxWorld < worldMax then e
  else if e.func == replaced then { e with maxWorld } else e

/-- Apply `f` to all entries of a typemap. -/
def mapEntries (n : Nat) (f : TypemapEntry → TypemapEntry) : Typemap → CM Typemap :=
  match n with
  | 0 => fun _ => outOfBudget
  | n + 1 => fun map => do
    let pairs (l : List (MtKey × Typemap)) := l.mapM fun (k, v) => do return (k, ← mapEntries n f v)
    match map with
    | .entries es => return .entries (es.map f)
    | .memory l => return .memory (← pairs l)
    | .level arg1 targ name1 tname linear any =>
      return .level (← pairs arg1) (← pairs targ) (← pairs name1) (← pairs tname) (linear.map f)
        (← mapEntries n f any)

/-- Delete a method: `jl_method_table_disable`, with what `_method_table_invalidate`
(`src/gf.c:3011-3020`) does to the cache. -/
def deleteMethod (n : Nat) (c : Cache) (uid : Nat) : CM Cache := do
  let world := c.mt.worldCounter
  let mt ← jlMethodTableDisable n c.mt c.mt.methods[uid]!
  return { c with mt, cache := ← mapEntries n (disableMtCache uid world) c.cache }

/-- `sig_match_fast`

Julia source: src/gf.c:5103-5121 @ 66a914b83c971861d1ff169732955a965a517586
```julia
STATIC_INLINE int sig_match_fast(jl_value_t *arg1t, jl_value_t **args, jl_value_t **sig, size_t n) JL_NOTSAFEPOINT
{
    // NOTE: This function is a huge performance hot spot!!
    if (arg1t != sig[0])
        return 0;
    size_t i;
    for (i = 1; i < n; i++) {
        jl_value_t *decl = sig[i];
        jl_value_t *a = args[i - 1];
        if (jl_typeof(a) != decl) {
            /*
              we are only matching concrete types here, and those types are
              hash-consed, so pointer comparison should work.
            */
            return 0;
        }
    }
    return 1;
}
```
-/
def sigMatchFast (arg1t : Val) (args sig : List Val) (n : Nat) : Bool :=
  if arg1t != sig[0]! then false
  else (List.range' 1 (n - 1)).all fun i => typeOf args[i - 1]! == sig[i]!

/-- The four `LOOP_BODY` tests of `jl_lookup_generic_` (`src/gf.c:5257-5270`): the first of the entries
`slots` of `call_cache` that serves the call. `nargs` counts the function. -/
def callCacheLookup (slots : List (Option TypemapEntry)) (F : Val) (args : List Val) (world : Nat) :
    Option TypemapEntry :=
  slots.findSome? fun entry? => entry?.bind fun entry =>
    let nargs := args.length + 1
    if nargs == entry.sig.nparams && sigMatchFast (typeOf F) args entry.sig.params nargs &&
        entry.minWorld ≤ world && world ≤ entry.maxWorld then some entry
    else none

/-- The test of `jl_lookup_generic_slow` (`src/gf.c:5180`) for what goes into `call_cache`. -/
def callCacheable (entry : TypemapEntry) : Bool := entry.isleafsig && entry.guardsigs == []

end JuliaLean.C.GfCache
