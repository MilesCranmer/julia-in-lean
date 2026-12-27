/-!
Model of `new` in inner constructors in `JuliaLowering/src/desugaring.jl` at
66a914b83c971861d1ff169732955a965a517586: how many fields the type promises to initialize, which
arguments run, how they are converted, and which object or error comes out.

A struct has fields of the types `Any`, `Int` and `Float64`. Its constructor chooses one of several
`new` calls. An argument logs its number and gives a value, or it is a splat of a tuple.

Left out: type parameters, a `new` inside an argument of another `new`, and `new` as the name of
another function.
-/

namespace JuliaLean.JuliaLowering.structs

inductive FTy where
  | any | int | float
  deriving DecidableEq, Repr, Inhabited

/-- `half n` is the `Float64` `n / 2`. -/
inductive V where
  | int (n : Int) | half (n : Int) | str (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- `alloc` is the error "invalid struct allocation" of the runtime. -/
inductive Err where
  | many | few | inexact | method | alloc
  deriving DecidableEq, Repr, Inhabited

inductive Arg where
  | one (n : Int) (v : V) | splat (n : Int) (vs : List V)
  deriving DecidableEq, Repr, Inhabited

/-- `new(args...)`, or `new(args...;)` with `semi`. -/
structure New where
  args : List Arg
  semi : Bool := false
  deriving DecidableEq, Repr, Inhabited

abbrev M (α : Type) := ExceptT Err (StateM (List Int)) α

def log (n : Int) : M Unit := modify (· ++ [n])

def V.isa : V → FTy → Bool
  | _, .any | .int _, .int | .half _, .float => true
  | _, _ => false

/-- `convert(T, v)` -/
def convert (t : FTy) (v : V) : Except Err V :=
  match t, v with
  | .any, v | .int, v@(.int _) | .float, v@(.half _) => .ok v
  | .int, .half n => if n % 2 = 0 then .ok (.int (n / 2)) else .error .inexact
  | .float, .int n => .ok (.half (2 * n))
  | _, .str _ => .error .method

/--
Julia source: JuliaLowering/src/desugaring.jl:3400-3419 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _new_call_convert_arg(ctx, full_struct_type, field_type, field_index, val)
    if is_core_Any(field_type)
        return val
    end
    # kt = head(field_type)
    # TODO: Allow kt == :identifier && kt in static_params to avoid fieldtype call?
    tmp = newsym(ctx, field_type, "")
    type_tmp = ssavar(ctx, field_type)
    @ast ctx field_type [:block
        [:(=) type_tmp [:call
            "fieldtype"::core
            full_struct_type
            field_index::value]]
        [:(=) tmp val] [:local tmp] [:always_defined tmp]
        [:if [:call "isa"::core tmp type_tmp]
            (::nothing)
            [:(=) tmp [:call "convert"::top type_tmp tmp]]]
        tmp
    ]
end
```
-/
def newCallConvertArg (t : FTy) (v : V) : M V :=
  if v.isa t then return v else liftExcept (convert t v)
where
  liftExcept : Except Err V → M V
    | .ok v => return v
    | .error e => throw e

def Arg.isSplat : Arg → Bool | .splat .. => true | _ => false

/-- The arguments without a splat: each one runs and is converted before the next one. -/
def convertArgs : List FTy → List Arg → M (List V)
  | t :: ts, .one n v :: as => do
    log n
    let v ← newCallConvertArg t v
    return v :: (← convertArgs ts as)
  | _, _ => return []

/-- `Core.tuple(args...)` -/
def tupleArgs : List Arg → M (List V)
  | [] => return []
  | .one n v :: as => do log n; return v :: (← tupleArgs as)
  | .splat n vs :: as => do log n; return vs ++ (← tupleArgs as)

def convertAll : List FTy → List V → M (List V)
  | t :: ts, v :: vs => do
    let v ← newCallConvertArg t v
    return v :: (← convertAll ts vs)
  | _, _ => return []

/-- The object with its first fields, from the runtime (`jl_new_structv`). `minInit` is the number of
fields that the type promises. -/
def alloc (minInit : Nat) (vs : List V) : M (List V) :=
  if vs.length < minInit then throw .alloc else return vs

/--
Julia source: JuliaLowering/src/desugaring.jl:3547-3662 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _rewrite_ctor_new_calls(ctx, ex0, global_struct_name, ctor_sparams::Vector{SyntaxTree},
                                 struct_typevars::Vector{SyntaxTree}, ctor_self,
                                 field_types::Vector{SyntaxTree})
    if is_leaf(ex0)
        return ex0
    elseif !_is_new_call(ex0)
        return mapchildren(
            e->_rewrite_ctor_new_calls(ctx, e, global_struct_name, ctor_sparams,
                                       struct_typevars, ctor_self, field_types),
            ex0
        )
    end
    # Rewrite a call to new()
    e0args = children(ex0)
    kw_arg_i = findfirst(e->(k = head(e); k == :kw), e0args)
    ex = if !isnothing(kw_arg_i)
        throw(LoweringError(e0args[kw_arg_i], "`new` does not accept keyword arguments"))
    elseif head(e0args[end]) === :parameters # flisp oversight
        if is_flisp_compat(ex0)
            @mknode(ex0; children=e0args[1:end-1])
        else
            throw(LoweringError(e0args[end], "`new` does not accept keyword arguments"))
        end
    else
        ex0
    end
    full_struct_type = if head(ex[1]) == :curly
        # new{A,B}(...)
        new_type_params = ex[1][2:end]
        n_type_splat = sum(head(t) == :... for t in new_type_params; init=0)
        n_type_nonsplat = length(new_type_params) - n_type_splat
        if n_type_splat == 0 && n_type_nonsplat < length(struct_typevars)
            throw(LoweringError(ex[1], "too few type parameters specified in `new{...}`"))
        elseif n_type_nonsplat > length(struct_typevars)
            throw(LoweringError(ex[1], "too many type parameters specified in `new{...}`"))
        end
        isempty(new_type_params) ? global_struct_name :
            @ast ctx ex[1] [:curly global_struct_name new_type_params...]
    elseif !isnothing(ctor_self)
        # new(...) in constructors
        ctor_self
    else
        # new(...) inside non-constructor inner functions
        if isempty(struct_typevars)
            global_struct_name
        else
            throw(LoweringError(ex[1], "too few type parameters specified in `new`"))
        end
    end
    new_args = mapsyntax(ex[2:end]) do e
        _rewrite_ctor_new_calls(ctx, e, global_struct_name, ctor_sparams,
                                struct_typevars, ctor_self, field_types)
    end
    n_splat = sum(head(t) == :... for t in new_args; init=0)
    n_nonsplat = length(new_args) - n_splat
    n_fields = length(field_types)
    function throw_n_fields_error(desc)
        @ast ctx ex [:call
            "throw"::core
            [:call
                "ArgumentError"::top
                "too $desc arguments in `new` (expected $n_fields)"::value
            ]
        ]
    end
    if n_nonsplat > n_fields
        return throw_n_fields_error("many")
    else
        # "Too few" args are allowed in partially initialized structs
    end
    if n_splat == 0
        @ast ctx ex [:block
            struct_type := full_struct_type
            [:new
                struct_type
                [_new_call_convert_arg(ctx, struct_type, type, i, name)
                 for (i, (name,type)) in enumerate(zip(new_args, field_types))]...
            ]
        ]
    else
        fields_all_Any = all(is_core_Any, field_types)
        if fields_all_Any
            @ast ctx ex [:block
                struct_type := full_struct_type
                [:splatnew
                    struct_type
                    # Note: `jl_new_structt` ensures length of this tuple is
                    # exactly the number of fields.
                    [:call "tuple"::core new_args...]
                ]
            ]
        else
            # `new` with splatted args which are symbolically not `Core.Any`
            # (might be `Any` at runtime but we can't know that here.)
            @ast ctx ex [:block
                args := [:call "tuple"::core new_args...]
                n_args := [:call "nfields"::core args]
                [:if
                    [:call "ult_int"::top n_args n_fields::value]
                    throw_n_fields_error("few")
                ]
                [:if
                    [:call "ult_int"::top n_fields::value n_args]
                    throw_n_fields_error("many")
                ]
                struct_type := full_struct_type
                [:new
                    struct_type
                    [_new_call_convert_arg(ctx, struct_type, type, i,
                         [:call "getfield"::core args i::value])
                     for (i, type) in enumerate(field_types)]...
                ]
            ]
        end
    end
end
```
-/
def runNew (fields : List FTy) (minInit : Nat) (c : New) : M (List V) := do
  if (c.args.filter (!·.isSplat)).length > fields.length then throw .many
  if !c.args.any (·.isSplat) then
    alloc minInit (← convertArgs fields c.args)
  else
    let vs ← tupleArgs c.args
    if vs.length < fields.length then throw .few
    if fields.length < vs.length then throw .many
    alloc minInit (← convertAll fields vs)

/--
Julia source: JuliaLowering/src/desugaring.jl:3664-3681 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _constructor_min_initialized(ex::SyntaxTree)
    if _is_new_call(ex)
        n = if any(head(e) == :... for e in ex[2:end])
            # Lowering ensures new with splats always inits all fields
            # or in the case of splatnew this is enforced by the runtime.
            typemax(Int)
        else
            numchildren(ex) - 1
        end
        min(n, minimum(_constructor_min_initialized, ex[2:end], init=typemax(Int)))
    elseif !is_leaf(ex)
        minimum((_constructor_min_initialized(e) for e in children(ex)), init=typemax(Int))
    else
        typemax(Int)
    end
end

# Let S be a struct we're defining in module M.  Below is a hack to allow its
```
-/
def newMinInitialized (c : New) : Option Nat :=
  if c.args.any (·.isSplat) then none else some (c.args.length + (if c.semi then 1 else 0))

/-- `min_initialized` of `expand_struct_def`: the smallest number over all `new` calls, but at most the
number of fields. -/
def minInitialized (fields : List FTy) (news : List New) : Nat :=
  news.foldl (fun m c => match newMinInitialized c with | none => m | some n => min m n) fields.length

/-- The constructor runs its `new` call number `i`. -/
def construct (fields : List FTy) (news : List New) (i : Fin news.length) : M (List V) :=
  runNew fields (minInitialized fields news) news[i]

end JuliaLean.JuliaLowering.structs
