import JuliaLean.JuliaLowering.src.linear_ir

/-!
What the programs of `linear_ir.lean` do: an evaluator for the trees that the pass gets
(`runTree`), and one for the statement lists that it returns (`runFlat`).

Both share the world `W`: a log, a list of `Bool`s that decides what `mt` and `cd` do, the
variables, and the exception stack. The exception stack is observable through `cx` and
`the_exception`.

`runTree` follows the Julia manual: `finally` runs once on each way out of its `try`, a `catch`
that ends without a new exception takes its exceptions off the stack, and a labeled block has the
value of the `break` that left it, or `nothing` if that `break` has none.

`runFlat` follows `eval_body` in `src/interpreter.c` and the handler functions in `src/rtutils.c`:

* `enter` pushes a handler and remembers the height of the exception stack (`jl_excstack_state`).
* `leave` pops one handler for each token. The model also checks that they are the handlers of
  those tokens, which Julia takes for granted.
* A throw pushes the exception, pops one handler and goes to its catch block. `rethrow` pushes
  nothing (`throw_internal(ct, NULL)`).
* `pop_exception` cuts the exception stack back to the height that `enter` remembered.

`Outcome.stuck` is an undefined behaviour of the statement list: an SSA value that was not
computed, a handler that does not match, a jump out of the list, or a `return` with an open
handler or a caught exception still on its stack.
-/

namespace JuliaLean.JuliaLowering.linear_ir

/-- Run-time values. `exc n` is the exception `E(n)` of the test programs. -/
inductive V where
  | int (n : Int) | bool (b : Bool) | nothing | fn (f : Fn)
  | exc (n : Int) | undefVar | typeError
  | range (a b : Int) | pair (a b : Int)
  deriving DecidableEq, Repr, Inhabited

/-- The number that a value is logged as. -/
def V.code : V → Int
  | int n => n
  | bool b => if b then 1 else 0
  | nothing => -1
  | undefVar => -2
  | typeError => -3
  | fn _ | range _ _ | pair _ _ => -4
  | exc n => 1000 + n

/-- The state of a program. Lists have the newest entry first. -/
structure W where
  log : List Int := []
  oracle : List Bool := []
  vars : List (Nat × Option V) := []
  excs : List V := []
  deriving DecidableEq, Repr, Inhabited

def W.get (w : W) (id : Nat) : Option V := (w.vars.lookup id).getD none
def W.set (w : W) (id : Nat) (v : Option V) : W := { w with vars := (id, v) :: w.vars }
def W.logged (w : W) (v : V) : W := { w with log := v.code :: w.log }
/-- Cut the exception stack back to height `h`. -/
def W.popTo (w : W) (h : Nat) : W := { w with excs := w.excs.drop (w.excs.length - h) }
/-- Take the next answer of the oracle. An empty oracle says `false`. -/
def W.ask (w : W) : Bool × W := (w.oracle.headD false, { w with oracle := w.oracle.tail })

/-- The result of a function call. -/
inductive CallResult where
  | val (v : V)
  /-- Throw a new exception. -/
  | throw (v : V)
  /-- Throw the current exception again. -/
  | rethrow
  /-- Not a call that the test programs make. -/
  | stuck

/-- Call a function. -/
def callFn : Fn → List V → W → CallResult × W
  | .lg, [x], w => (.val x, w.logged x)
  | .mt, [x], w => let (b, w) := (w.logged x).ask; (if b then .throw (.exc x.code) else .val x, w)
  | .cd, [x], w => let (b, w) := (w.logged x).ask; (.val (.bool b), w)
  | .cx, [], w =>
    let n := w.excs.reverse.foldl (fun a v => (a * 31 + v.code + 5) % 1000003) 0
    (.val (.int n), w.logged (.int n))
  | .thr, [x], w => (.throw (.exc x.code), w)
  | .rethrow, [], w => (if w.excs.isEmpty then .stuck else .rethrow, w)
  | .egal, [a, b], w => (.val (.bool (a = b)), w)
  | .notInt, [.bool b], w => (.val (.bool !b), w)
  | .colon, [.int a, .int b], w => (.val (.range a b), w)
  | .iterate, [.range a b], w => (.val (if a ≤ b then .pair a a else .nothing), w)
  | .iterate, [.range _ b, .int s], w =>
    (.val (if s = b then .nothing else .pair (s + 1) (s + 1)), w)
  | .getfield, [.pair a _, .int 1], w => (.val (.int a), w)
  | .getfield, [.pair _ b, .int 2], w => (.val (.int b), w)
  | _, _, w => (.stuck, w)

/-! ### Trees -/

/-- How the evaluation of a tree ends. -/
inductive O where
  | val (v : V) | brk (l : Lab) (v : V) | ret (v : V) | goto (l : Lab)
  /-- The exception is on top of the exception stack. -/
  | thr
  | stuck | fuel
  deriving DecidableEq, Repr, Inhabited

mutual
/-- `@label l` is somewhere in this tree. -/
def hasLab (l : Lab) : Ex → Bool
  | .mk (.symboliclabel l') _ => l == l'
  | .mk _ cs => hasLabL l cs
def hasLabL (l : Lab) : List Ex → Bool
  | [] => false
  | e :: es => hasLab l e || hasLabL l es
end

/-- The evaluator of subtrees. With `some l`, evaluation starts at `@label l`, which is in the tree. -/
abbrev Eval := Option Lab → Ex → W → O × W

def raise (v : V) (w : W) : O × W := (.thr, { w with excs := v :: w.excs })

/-- Read a variable or an SSA value. -/
def readVar (bs : List BInfo) (id : Nat) (w : W) : O × W :=
  match bs[id - 1]? with
  | some { kind := .global f, .. } => (.val (.fn f), w)
  | some b => match w.get id with
    | some v => (.val v, w)
    | none => if b.isSsa then (.stuck, w) else raise .undefVar w
  | none => (.stuck, w)

/-- Evaluate statements in order. The value is the last one. -/
def evalSeq (ev : Eval) : Option Lab → List Ex → V → W → O × W
  | _, [], v, w => (.val v, w)
  | seek, e :: es, _, w =>
    match ev seek e w with
    | (.val v, w) => evalSeq ev none es v w
    | r => r

/-- Evaluate arguments from left to right. -/
def evalArgs (ev : Eval) : List Ex → W → (O ⊕ List V) × W
  | [], w => (.inr [], w)
  | e :: es, w =>
    match ev none e w with
    | (.val v, w) => match evalArgs ev es w with
      | (.inr vs, w) => (.inr (v :: vs), w)
      | r => r
    | (o, w) => (.inl o, w)

/-- The terms of `&&` (`stop = false`) or `||` (`stop = true`). -/
def evalTerms (ev : Eval) (stop : Bool) : Option Lab → List Ex → W → O × W
  | _, [], w => (.val (.bool !stop), w)
  | seek, [e], w => ev seek e w
  | seek, e :: es, w =>
    match ev seek e w with
    | (.val (.bool b), w) => if b = stop then (.val (.bool stop), w) else evalTerms ev stop none es w
    | (.val _, w) => raise .typeError w
    | r => r

/-- Continue with a value. -/
@[inline] def bindO (r : O × W) (k : V → W → O × W) : O × W :=
  match r with
  | (.val v, w) => k v w
  | r => r

/-- Start at the first tree that holds the label. -/
def fromLabel : Option Lab → List Ex → List Ex
  | none, es => es
  | some l, es => es.dropWhile (!hasLab l ·)

/-- `l` is wanted, and it is in `e`. -/
def seekIn (seek : Option Lab) (e : Ex) : Bool := match seek with
  | some l => hasLab l e
  | none => false

/-- Evaluate the last part of a loop: another round, or its value `nothing`. -/
def again (ev : Eval) (loop : Ex) (c : V) (w : W) : O × W :=
  match c with
  | .bool true => ev none loop w
  | .bool false => (.val .nothing, w)
  | _ => raise .typeError w

/-- One tree node. `ev` evaluates subtrees, and `e` itself for the next round of a loop. -/
def evalNode (bs : List BInfo) (ev : Eval) (seek : Option Lab) (e : Ex) (w : W) : O × W :=
  match e.head, e.children with
  | .bindingid id, _ => readVar bs id w
  | .int n, _ => (.val (.int n), w)
  | .bool b, _ => (.val (.bool b), w)
  | .nothing, _ | .symboliclabel _, _ | .tombstone, _ => (.val .nothing, w)
  | .top f, _ | .core f, _ => (.val (.fn f), w)
  | .theException, _ => match w.excs with
    | v :: _ => (.val v, w)
    | [] => (.stuck, w)
  | .isdefined, [.mk (.bindingid id) _] => (.val (.bool (w.get id).isSome), w)
  | .newvar, [.mk (.bindingid id) _] => (.val .nothing, w.set id none)
  | .call, args =>
    -- A jump into the arguments of a call has no meaning: the earlier arguments are not evaluated.
    if seek.isSome then (.stuck, w) else
    match evalArgs ev args w with
    | (.inr (.fn f :: vs), w) => match callFn f vs w with
      | (.val v, w) => (.val v, w)
      | (.throw v, w) => raise v w
      | (.rethrow, w) => (.thr, w)
      | (.stuck, w) => (.stuck, w)
    | (.inr _, w) => (.stuck, w)
    | (.inl o, w) => (o, w)
  | .assign, [.mk (.bindingid id) _, rhs] => bindO (ev seek rhs w) fun v w => (.val v, w.set id (some v))
  | .assign, [.mk .placeholder _, rhs] => ev seek rhs w
  | .block, es => evalSeq ev seek (fromLabel seek es) .nothing w
  | .symbolicblock l, [body] =>
    match ev seek body w with
    | (.brk l' v, w) => if l = l' then (.val v, w) else (.brk l' v, w)
    | r => r
  | .brk l, [] => (.brk l .nothing, w)
  | .brk l, [e] => bindO (ev seek e w) fun v w => (.brk l v, w)
  | .symbolicgoto l, _ => (.goto l, w)
  | .ret, [e] => bindO (ev seek e w) fun v w => (.ret v, w)
  | .removable, [e] => ev seek e w
  | .and, es => evalTerms ev false seek (fromLabel seek es) w
  | .or, es => evalTerms ev true seek (fromLabel seek es) w
  | .ite, c :: t :: e =>
    let els (w : W) := match e with
      | e :: _ => ev seek e w
      | [] => (.val .nothing, w)
    if seekIn seek t then ev seek t w
    else if e.any (seekIn seek) then els w
    else bindO (ev seek c w) fun
      | .bool true, w => ev none t w
      | .bool false, w => match e with
        | e :: _ => ev none e w
        | [] => (.val .nothing, w)
      | _, w => raise .typeError w
  | .while_, [c, body] =>
    if seekIn seek body then bindO (ev seek body w) fun _ w => ev none e w
    else bindO (ev seek c w) fun
      | .bool true, w => bindO (ev none body w) fun _ w => ev none e w
      | .bool false, w => (.val .nothing, w)
      | _, w => raise .typeError w
  | .doWhile, [body, c] =>
    if seekIn seek c then bindO (ev seek c w) (again ev e)
    else bindO (ev seek body w) fun _ w => bindO (ev none c w) (again ev e)
  | .trycatchelse, t :: c :: e =>
    if seekIn seek t || seekIn seek c then (.stuck, w) else
    let h := w.excs.length
    match (if e.any (seekIn seek) then (.val .nothing, w) else ev none t w) with
    | (.thr, w) => match ev none c w with
      | (.thr, w) => (.thr, w)
      | (o, w) => (o, w.popTo h)
    | (.val v, w) => match e with
      | e :: _ => ev seek e w
      | [] => (.val v, w)
    | r => r
  | .tryfinally, [t, f] =>
    if seek.isSome then (.stuck, w) else
    let h := w.excs.length
    match ev none t w with
    | (.stuck, w) => (.stuck, w)
    | (.fuel, w) => (.fuel, w)
    | (o, w) => match ev none f w with
      | (.val _, w) => (o, w)
      | (.thr, w) => (.thr, w)
      | (o, w) => (o, w.popTo h)
  | _, _ => (.stuck, w)

/-- Evaluate a tree. A `@goto` goes to the innermost tree that holds its label, and evaluation
starts there again from the label. -/
def eval (bs : List BInfo) : Nat → Eval
  | 0, _, _, w => (.fuel, w)
  | n + 1, seek, e, w =>
    match evalNode bs (eval bs n) seek e w with
    | (.goto l, w) => if hasLab l e then eval bs n (some l) e w else (.goto l, w)
    | r => r

/-- What a caller sees: the returned value or the exception. -/
inductive Outcome where
  | ret (v : V) | throw (v : V) | stuck | fuel
  deriving DecidableEq, Repr, Inhabited

/-- The outcome, the log in order, and the answers that the program did not ask for. -/
structure Result where
  out : Outcome
  log : List Int
  oracle : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Run a lambda on argument values. -/
def runTree (fuel : Nat) (lam : Lambda) (args : List V) (oracle : List Bool) : Result :=
  let vars := (lam.params.zip args).map fun (id, v) => (id, some v)
  let (o, w) := eval lam.bindings fuel none lam.body { oracle, vars }
  let out := match o with
    | .val v | .ret v => if w.excs.isEmpty then .ret v else .stuck
    | .thr => match w.excs with
      | v :: _ => .throw v
      | [] => .stuck
    | .fuel => .fuel
    | _ => .stuck
  ⟨out, w.log.reverse, w.oracle⟩

/-! ### Statement lists -/

/-- The state of `eval_body`. `ssa` and `toks` are the results of the statements that ran:
a value, or for an `enter` the height of the exception stack. A handler is its catch label and
the number of its `enter`. `w.vars` holds the slots. -/
structure FS where
  pc : Nat := 1
  ssa : List (Nat × V) := []
  toks : List (Nat × Nat) := []
  handlers : List (Nat × Nat) := []
  w : W
  deriving Inhabited

/-- A step gives a new state or ends the run. -/
abbrev Step := (Outcome × W) ⊕ FS

def stuck (s : FS) : Step := .inl (.stuck, s.w)

/-- Go to the innermost handler, or leave the function. The exception is on the stack. -/
def unwind (s : FS) : Step :=
  match s.handlers, s.w.excs with
  | (c, _) :: hs, _ => .inr { s with pc := c, handlers := hs }
  | [], v :: _ => .inl (.throw v, s.w)
  | [], [] => stuck s

def raiseF (v : V) (s : FS) : Step := unwind { s with w := { s.w with excs := v :: s.w.excs } }

/-- Read an operand and continue. -/
def operand (e : Ex) (s : FS) (k : V → Step) : Step :=
  match e.head with
  | .ssavalue i => match s.ssa.lookup i with
    | some v => k v
    | none => stuck s
  | .slot i => match s.w.get i with
    | some v => k v
    | none => raiseF .undefVar s
  | .globalref f | .top f | .core f => k (.fn f)
  | .int n => k (.int n)
  | .bool b => k (.bool b)
  | .nothing => k .nothing
  | _ => stuck s

def operands : List Ex → FS → (List V → Step) → Step
  | [], _, k => k []
  | e :: es, s, k => operand e s fun v => operands es s fun vs => k (v :: vs)

/-- Evaluate the right side of an assignment, or a statement that has a value. -/
def rvalue (e : Ex) (s : FS) (k : V → FS → Step) : Step :=
  match e with
  | .mk .call args => operands args s fun
    | .fn f :: vs => match callFn f vs s.w with
      | (.val v, w) => k v { s with w }
      | (.throw v, w) => raiseF v { s with w }
      | (.rethrow, w) => unwind { s with w }
      | (.stuck, _) => stuck s
    | _ => stuck s
  | .mk .isdefined [.mk (.slot i) _] => k (.bool (s.w.get i).isSome) s
  | .mk .theException _ => match s.w.excs with
    | v :: _ => k v s
    | [] => stuck s
  | _ => operand e s fun v => k v s

/-- Pop one handler for each token, innermost first. -/
def popHandlers : List Ex → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], hs => some hs
  | .mk (.ssavalue i) _ :: ts, (_, j) :: hs => if i = j then popHandlers ts hs else none
  | _, _ => none

/-- Run one statement. -/
def stepStmt (st : Ex) (s : FS) : Step :=
  let next := { s with pc := s.pc + 1 }
  match st with
  | .mk .assign [.mk (.slot i) _, rhs] => rvalue rhs next fun v s => .inr { s with w := s.w.set i (some v) }
  | .mk .newvar [.mk (.slot i) _] => .inr { next with w := s.w.set i none }
  | .mk .goto [.mk (.label l) _] => .inr { s with pc := l }
  | .mk .gotoifnot [c, .mk (.label l) _] => operand c next fun
    | .bool true => .inr next
    | .bool false => .inr { s with pc := l }
    | _ => raiseF .typeError next
  | .mk .ret [e] => operand e next fun v =>
    if s.handlers.isEmpty && s.w.excs.isEmpty then .inl (.ret v, next.w) else stuck s
  | .mk .enter [.mk (.label l) _] => .inr { next with
      toks := (s.pc, s.w.excs.length) :: s.toks, handlers := (l, s.pc) :: s.handlers }
  | .mk .leave ts => match popHandlers ts s.handlers with
    | some hs => .inr { next with handlers := hs }
    | none => stuck s
  | .mk .popException [.mk (.ssavalue i) _] => match s.toks.lookup i with
    | some h => if h ≤ s.w.excs.length then .inr { next with w := s.w.popTo h } else stuck s
    | none => stuck s
  | _ => rvalue st next fun v s' => .inr { s' with ssa := (s.pc, v) :: s'.ssa }

def runStmts (code : List Ex) : Nat → FS → Outcome × W
  | 0, s => (.fuel, s.w)
  | n + 1, s =>
    match code[s.pc - 1]? with
    | none => (.stuck, s.w)
    | some st => match stepStmt st s with
      | .inr s => runStmts code n s
      | .inl r => r

/-- Run the statements of a lambda with `nargs` arguments. -/
def runFlat (fuel : Nat) (code : List Ex) (args : List V) (oracle : List Bool) : Result :=
  let vars := (List.range' 1 args.length).zip (args.map some)
  let (out, w) := runStmts code fuel { w := { oracle, vars } }
  ⟨out, w.log.reverse, w.oracle⟩

end JuliaLean.JuliaLowering.linear_ir
