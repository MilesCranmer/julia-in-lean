import JuliaLean.JuliaLowering.src.desugaring.functions

/-!
What a call of a function with optional and keyword arguments does, by the manual
(`doc/src/manual/functions.md`, "Optional Arguments", "Keyword Arguments" and "Evaluation Scope of
Default Values"), without generated methods:

* the missing arguments get their default values from left to right, and a default is evaluated only
  when the argument is missing;
* a default sees only the arguments before it, and the static parameters that these arguments fix;
* then the arguments must match the declared types.

A type variable that the arguments so far do not fix is an error in a default value here
(`undefVar`). The properties say nothing about such calls.
-/

namespace JuliaLean.JuliaLowering.functions.Rules

/-- The variables that a default value sees after the arguments `ps` got the values `vs`, or `none` if
these do not match their types. -/
def scope (sp : List TV) (ps : List Param) (vs : List V) : Option Env := do
  let cs ← matchSig sp ((ps.map (·.ty)).zip vs)
  return (ps.map (·.name)).zip (vs.map some)
    ++ sp.map fun tv => (tv.name, (cs.lookup tv.name).map .type)

/-- Give each missing argument its default value, or the value in `given`. `ps` and `vs` are the
arguments so far. -/
def fill (g : NT) (sp : List TV) (given : Name → Option V) :
    List Param → List V → List (Param × E) → M (List V)
  | _, vs, [] => return vs
  | ps, vs, (p, e) :: l => do
    let v ← match given p.name with
      | some v => pure v
      | none => match scope sp ps vs with
        | some env => eval g env e
        | none => throw .method
    fill g sp given (ps ++ [p]) (vs ++ [v]) l

/-- `f(args...; nt...)` -/
def callM (d : Def) (g : NT) (nt : NT) (args : List V) : M Out := do
  let nreq := d.req.length
  let nopt := d.opt.length
  if args.length < nreq || (d.va.isNone && args.length > nreq + nopt) then throw .method
  let npos := min args.length (nreq + nopt)
  let missing := d.opt.drop (npos - nreq)
  let ps := d.req ++ (d.opt.take (npos - nreq)).map (·.1)
  let pos ← fill g d.sp (fun _ => none) ps (args.take npos) missing
  let va := args.drop npos
  let kws := d.kws.map fun (p, e) => (p, e.getD (.undefKw p.name))
  let ps := d.req ++ d.opt.map (·.1)
  let all ← fill g d.sp (fun x => nt.lookup x) ps pos kws
  let rest := nt.filter fun p => !d.kws.any (·.1.name == p.1)
  if !d.rest && !rest.isEmpty then throw .method
  let types := (ps ++ d.kws.map (·.1)).map (·.ty)
  let some cs := matchSig d.sp (types.zip all ++ va.map ((d.va.map (·.ty)).getD .any, ·)) | throw .method
  return { args := all.drop pos.length ++ pos, va, rest, sp := d.sp.map fun tv => cs.lookup tv.name }

def call (d : Def) (g : NT) (nt : NT) (args : List V) : Except Err Out × List Int :=
  let (o, log) := (callM d (g ++ baseGlobals) nt args).run []
  (o, log.reverse)

end JuliaLean.JuliaLowering.functions.Rules
