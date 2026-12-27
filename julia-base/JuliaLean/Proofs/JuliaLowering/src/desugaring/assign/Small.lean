import JuliaLean.Proofs.JuliaLowering.src.desugaring.assign.Family

/-!
Bounded checks of the whole pass for comparison chains, broadcasting, updating assignments and
loops. `lg(x)` logs `x`, so the logs show how often and in which order operands are evaluated.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.desugaring.assign

open JuliaLean.JuliaLowering.desugar

/-- `x` -/
def x : Ex := v 0
/-- `lg(e)` -/
def lg (e : Ex) : Ex := fn .lg [e]
def f (f : F) : Ex := lf (.fn .ident f)
def dotop (g : F) : Ex := nd .dotop [f g]

/-! ### Comparison chains -/

/-- `a op b op c ...` -/
def comparison : List Ex → List Ex → Ex
  | t :: ts, os => nd .comparison (t :: (os.zip ts).flatMap fun (o, t) => [o, t])
  | [], _ => int 0

/-- In `a < b .< c`, `b` runs before `a`. The manual leaves the order in a chain open. -/
def dotLast (os : List Ex) : Bool := (os.zip (os.drop 1)).any fun (a, b) => !isDotted a && isDotted b

/-- Chains of two and three comparisons with `<`, `.<` and `==` between the numbers `lg(1)` and
`lg(2)`, without `.<` after `<` or `==`, and chains of two `.<` where an operand can also be the
vector `lg(arr(1, 2))` -/
def comparisons : List Ex :=
  let numbers : List Ex := [lg (int 1), lg (int 2)]
  (((lists [f .lt, dotop .lt, f .eq] 2).filter (!dotLast ·)).flatMap fun os =>
    (lists numbers 3).map fun ts => comparison ts os) ++
  (((lists [f .lt, dotop .lt] 3).filter (!dotLast ·)).flatMap fun os =>
    (lists numbers 4).map fun ts => comparison ts os) ++
  (lists (lg (fn .arr [int 1, int 2]) :: numbers) 3).map fun ts =>
    comparison ts [dotop .lt, dotop .lt]

/-! ### Broadcasting -/

/-- `a`, `lg(a)`, `lg(2)` and `(1, 2)` for a vector `a` -/
def leaves : List Ex := [v 0, lg (v 0), lg (int 2), tup [int 1, int 2]]
/-- `p .+ q` and `p .* q` -/
def dots1 : List Ex := (lists leaves 2).flatMap fun ls =>
  [nd .dotcall (f .add :: ls), nd .dotcall (f .mul :: ls)]
/-- `(p .+ q) .* r` and `r .* (p .+ q)`, which the pass fuses to one loop -/
def dots2 : List Ex := (lists leaves 3).flatMap fun
  | [p, q, r] => [nd .dotcall [f .mul, nd .dotcall [f .add, p, q], r],
      nd .dotcall [f .mul, r, nd .dotcall [f .add, p, q]]]
  | _ => []
/-- `(lg(a) .= e; a)`, `(a[1:2] .+= e; a)` and `z = e` in `let a = arr(3, 4)` -/
def broadcasts : List Ex :=
  let inLet (es : List Ex) : Ex := letIn [assign (v 0) (fn .arr [int 3, int 4])] es
  (dots1 ++ dots2).map (fun e => inLet [e]) ++
  dots1.flatMap fun e => [inLet [nd .dotassign [lg (v 0), e], v 0],
    inLet [nd .dotupdate [ref (v 0) [fn .colon [int 1, int 2]], f .add, e], v 0]]

/-! ### Indexing and updating assignments -/

/-- Indices of a matrix `m`: `lg(1)`, `end`, `begin`, `lg(end)` and `a[end]` -/
def indices : List Ex :=
  [lg (int 1), lf (.ident .end_), lf (.ident .begin_), lg (lf (.ident .end_)),
    ref (v 2) [lf (.ident .end_)]]
/-- `z = e; (m, z)` for `e` in `lg(m)[i, j]`, `lg(m)[i, j] += lg(5)` and `m[i, j] *= m[j, i]`, and
the same with `box` fields -/
def updates : List Ex :=
  let inLet (e : Ex) : Ex := letIn [assign (v 0) (fn .mat [int 3, int 4, int 5, int 6]),
      assign (v 2) (fn .arr [int 2, int 1]), assign (v 3) (fn .box [int 7]), v 4]
    [assign (v 4) (block [e]), tup [v 0, v 3, v 4]]
  let field : Ex := nd .dot [lg (v 3), lf (.symbol (.user 0))]
  (lists indices 2).flatMap (fun is => [inLet (ref (lg (v 0)) is),
    inLet (nd .update [ref (lg (v 0)) is, f .add, lg (int 5)]),
    inLet (nd .update [ref (v 0) is, f .mul, ref (v 0) is.reverse])]) ++
  [inLet (nd .update [field, f .add, lg (int 5)]), inLet (assign (nd .dot [v 3, lf (.symbol (.user 0))]) (lg (int 5)))]

/-! ### Loops -/

/-- `x == 2 && s`, and nothing -/
def exits : List Ex :=
  [int 0, nd .and [call (f .eq) [v 0, int 2], nd .break_ []],
    nd .and [call (f .eq) [v 0, int 2], nd .continue_ []], assign (v 0) (int 9),
    nd .break_ []]
/-- `for x in 1:3, y in 1:x` and variants with `outer` and two loops, with an exit before and
after `lg(x); lg(y)`. At the end the outer variables are shown. -/
def loops : List Ex :=
  let inLet (e : Ex) : Ex := letIn [assign (v 0) (int 7), assign (v 2) (int 8)] [e, tup [v 0, v 2]]
  let outer (e : Ex) : Ex := nd .outer [e]
  let rx := fn .colon [int 1, int 3]
  let ry := fn .colon [int 1, v 0]
  [v 0, outer (v 0)].flatMap fun tx => [v 2, outer (v 2)].flatMap fun ty =>
    (lists exits 2).flatMap fun
      | [e1, e2] =>
        let body := block [e1, lg (v 0), lg (v 2), e2]
        [inLet (nd .for_ [inIter [(tx, rx), (ty, ry)], body]),
          inLet (nd .for_ [inIter [(tx, rx)], block [e1, nd .for_ [inIter [(ty, ry)], body], e2]])]
      | _ => []

theorem comparisons_good : comparisons.all good = true := by decide +kernel
theorem broadcasts_good0 : (broadcasts.take 100).all good = true := by decide +kernel
theorem broadcasts_good1 : (broadcasts.drop 100).all good = true := by decide +kernel
theorem updates_good : updates.all good = true := by decide +kernel
theorem loops_good0 : (loops.take 100).all good = true := by decide +kernel
theorem loops_good1 : (loops.drop 100).all good = true := by decide +kernel

theorem all_split {es : List Ex} (n : Nat) (h0 : (es.take n).all good = true)
    (h1 : (es.drop n).all good = true) : es.all good = true := by
  rw [← List.take_append_drop n es, List.all_append, h0, h1]; rfl

/-- Each comparison chain gives the same value, and evaluates the same operands in the same
order. -/
def ComparisonsSmall : Prop := AllKept comparisons
theorem comparisonsSmall : ComparisonsSmall := allKept comparisons_good

/-- Fused broadcasting gives the arrays of one loop for each call. -/
def BroadcastSmall : Prop := AllKept broadcasts
theorem broadcastSmall : BroadcastSmall := allKept (all_split 100 broadcasts_good0 broadcasts_good1)

/-- The array, the indices and the right side run once, and `begin` and `end` belong to the
innermost array. -/
def UpdatesSmall : Prop := AllKept updates
theorem updatesSmall : UpdatesSmall := allKept updates_good

/-- Loop variables are new in each round, `outer` ones are kept, and `break` leaves all loops of
one `for`. -/
def LoopsSmall : Prop := AllKept loops
theorem loopsSmall : LoopsSmall := allKept (all_split 100 loops_good0 loops_good1)

end JuliaLean.Proofs.JuliaLowering.src.desugaring.assign
