import JuliaLean.Proofs.JuliaLowering.src.linear_ir.Spec

/-!
A bounded check of the ways out of `try`: every pair of ways to leave the parts of seven shapes of
`try`, inside a loop and as the last expression of a function.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.linear_ir

open JuliaLean.JuliaLowering.linear_ir

private def call1 (f : Nat) (n : Int) : Ex := .mk .call [bid f, leaf (.int n)]
private def lg (n : Int) : Ex := call1 1 n
private def cd (n : Int) : Ex := call1 2 n
private def mt (n : Int) : Ex := call1 3 n
private def cx : Ex := .mk .call [bid 4]
private def seq (es : List Ex) : Ex := .mk .block es

/-- Ways to leave a block: at its end, with a `return`, and with a call that may throw. -/
def exits : List Ex := [
  lg 1,
  .mk .ret [leaf (.int 7)],
  .mk .ret [mt 7],
  seq [mt 1, lg 2],
  seq [.mk .and [cd 1, .mk .ret [lg 3]], lg 2]]

/-- The same for a block in a loop, with `break` and `continue`. -/
def loopExits : List Ex := exits ++ [
  .mk (.brk .loopExit) [],
  .mk (.brk .loopCont) [],
  seq [.mk .and [cd 1, .mk (.brk .loopExit) []], mt 2]]

/-! Shapes of `try` with two parts. The other parts log a number or the exception stack. -/

/-- `try a finally b end` -/
def shape0 (a b : Ex) : Ex := .mk .tryfinally [a, seq [b, lg 8]]
/-- `try a catch; b end` -/
def shape1 (a b : Ex) : Ex := .mk .trycatchelse [a, seq [cx, b]]
/-- `try mt(5) catch; a else b end` -/
def shape2 (a b : Ex) : Ex := .mk .trycatchelse [mt 5, a, b]
/-- `try a catch; b finally lg(8) end` -/
def shape3 (a b : Ex) : Ex := .mk .tryfinally [.mk .trycatchelse [a, b], seq [cx, lg 8]]
/-- `try try a finally lg(7) end; b finally lg(8) end` -/
def shape4 (a b : Ex) : Ex := .mk .tryfinally [seq [.mk .tryfinally [a, lg 7], b], lg 8]
/-- `try try a finally lg(8) end catch; b end` -/
def shape5 (a b : Ex) : Ex := .mk .trycatchelse [.mk .tryfinally [a, lg 8], seq [cx, b]]
/-- `try mt(5) catch; try a finally lg(8) end; b end` -/
def shape6 (a b : Ex) : Ex := .mk .trycatchelse [mt 5, seq [.mk .tryfinally [a, seq [cx, lg 8]], b]]

def shapes : List (Ex → Ex → Ex) := [shape0, shape1, shape2, shape3, shape4, shape5, shape6]

private def fn (body : Ex) : Lambda where
  bindings := [{ kind := .global .lg }, { kind := .global .cd }, { kind := .global .mt },
    { kind := .global .cx }]
  params := []
  locals := []
  body := body

/-- `f() = (while cd(0); try ... end; lg(9); end; cx(); lg(10))` -/
def inLoop (t : Ex) : Lambda :=
  fn (seq [.mk (.symbolicblock .loopExit) [.mk .while_ [cd 0,
    .mk (.symbolicblock .loopCont) [seq [t, lg 9]]]], cx, lg 10])

/-- `f() = try ... end` -/
def inTail (t : Ex) : Lambda := fn t

/-- Answers of `cd` and `mt`: which conditions hold and which calls throw. Later answers are
`false`. -/
def oracles : List (List Bool) :=
  [[true], [true, true], [true, false, true], [true, true, true, true]]

/-- The code of `lam` runs like its tree for these answers, and passes the static checks. -/
def good (lam : Lambda) : Bool :=
  match compileLambda 30 lam with
  | .error _ => false
  | .ok code =>
    labelsInRange code && ssaDominated code && balanced code &&
    oracles.all fun o =>
      let r := runTree 60 lam [] o
      r.out != .fuel && r.out != .stuck && runFlat 400 code [] o == r

/-- Each way out of one part of the shape, while the other part throws or logs. -/
def family (s : Ex → Ex → Ex) : List Lambda :=
  (loopExits.map fun a => inLoop (s a (lg 4))) ++ (loopExits.map fun b => inLoop (s (mt 4) b)) ++
  (exits.map fun a => inTail (s a (lg 4)))

theorem family0 : (family shape0).all good = true := by decide +kernel
theorem family1 : (family shape1).all good = true := by decide +kernel
theorem family2 : (family shape2).all good = true := by decide +kernel
theorem family3 : (family shape3).all good = true := by decide +kernel
theorem family4 : (family shape4).all good = true := by decide +kernel
theorem family5 : (family shape5).all good = true := by decide +kernel
theorem family6 : (family shape6).all good = true := by decide +kernel

theorem family_good : ∀ s ∈ shapes, (family s).all good = true := by
  intro s hs
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact family0
  · exact family1
  · exact family2
  · exact family3
  · exact family4
  · exact family5
  · exact family6

/-- Every program of `family` compiles. Its code passes the static checks, and for each list in
`oracles` it has the log, the result and the exception of the tree. -/
def TryExitsSmall : Prop :=
  ∀ s ∈ shapes, ∀ lam ∈ family s, ∃ code, compileLambda 30 lam = .ok code ∧
    labelsInRange code = true ∧ ssaDominated code = true ∧ balanced code = true ∧
    ∀ o ∈ oracles, (runTree 60 lam [] o).out ≠ .fuel ∧ (runTree 60 lam [] o).out ≠ .stuck ∧
      runFlat 400 code [] o = runTree 60 lam [] o

theorem tryExitsSmall : TryExitsSmall := by
  intro s hs lam hlam
  have h := List.all_eq_true.mp (family_good s hs) lam hlam
  unfold good at h
  split at h
  · cases h
  · rename_i code hc
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    exact ⟨code, hc, h.1.1.1, h.1.1.2, h.1.2, fun o ho => ⟨(h.2 o ho).1.1, (h.2 o ho).1.2, (h.2 o ho).2⟩⟩

end JuliaLean.Proofs.JuliaLowering.src.linear_ir
