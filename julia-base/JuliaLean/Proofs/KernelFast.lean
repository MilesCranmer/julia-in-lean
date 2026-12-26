import JuliaLean.Proofs.KernelFast.Attr
open Lean Meta Elab Command

/-!
`kernel_fast f` defines `f.kfast`, a function equal to `f` that a kernel evaluates with far fewer
steps, and proves `f.kfast_eq : f = f.kfast`.

A model is written for reading: `do` blocks, `if`, `match`, instance arithmetic and structural
recursion. To evaluate one step of it, a kernel unfolds type class instances, matchers, `Decidable`
instances and `brecOn`. `f.kfast` calls the recursors directly:

* rewrite rules (the `kfast` simp set) turn library functions and conditions into the definitions
  below, and other model functions into their `kfast` versions;
* definitional unfolding then removes instances, matchers and monad operations;
* structural recursion on `Nat` or `List` becomes one call of the recursor.

`fast_decide` proves a goal `check = true`: it rewrites the goal to the `kfast` versions and then
runs `decide +kernel`. The statement of the theorem does not change, and nothing here is trusted: a
kernel checks every `f.kfast_eq`.
-/

namespace JuliaLean.Proofs.KernelFast

/-! ### Conditions -/

@[reducible] noncomputable def cond' {α : Sort u} (b : Bool) (x y : α) : α :=
  Bool.rec (motive := fun _ => α) y x b
@[reducible] noncomputable def dcond {α : Sort u} (d : Bool) (x y : α) : α := cond' d x y

theorem cond_eq (b : Bool) (x y : α) : (bif b then x else y) = cond' b x y := by cases b <;> rfl
theorem ite_bool (b : Bool) {i : Decidable (b = true)} (x y : α) :
    @ite _ (b = true) i x y = cond' b x y := by cases b <;> simp [cond']
theorem ite_boolf (b : Bool) {i : Decidable (b = false)} (x y : α) :
    @ite _ (b = false) i x y = cond' b y x := by cases b <;> simp [cond']
theorem ite_not (p : Prop) {i : Decidable (¬p)} (x y : α) [d : Decidable p] :
    @ite _ (¬p) i x y = @ite _ p d y x := by by_cases h : p <;> simp [h]
theorem ite_and (p q : Prop) {i : Decidable (p ∧ q)} (x y : α) [dp : Decidable p] [dq : Decidable q] :
    @ite _ (p ∧ q) i x y = @ite _ p dp (@ite _ q dq x y) y := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
theorem ite_or (p q : Prop) {i : Decidable (p ∨ q)} (x y : α) [dp : Decidable p] [dq : Decidable q] :
    @ite _ (p ∨ q) i x y = @ite _ p dp x (@ite _ q dq x y) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem cond_not (b : Bool) (x y : α) : cond' (cond' b false true) x y = cond' b y x := by cases b <;> rfl

local macro "cnd%" t:term:max b:term:max x:term:max y:term:max : term =>
  `(Bool.rec (motive := fun _ => $t) $y $x $b)

noncomputable def ibeq (a b : Int) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun n => Int.rec (motive := fun _ => Bool) (fun m => Nat.beq n m) (fun _ => false) b)
    (fun n => Int.rec (motive := fun _ => Bool) (fun _ => false) (fun m => Nat.beq n m) b) a
noncomputable def ible (a b : Int) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun n => Int.rec (motive := fun _ => Bool) (fun m => Nat.ble n m) (fun _ => false) b)
    (fun n => Int.rec (motive := fun _ => Bool) (fun _ => true) (fun m => Nat.ble m n) b) a
noncomputable def iblt (a b : Int) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun n => Int.rec (motive := fun _ => Bool) (fun m => Nat.ble (Nat.succ n) m) (fun _ => false) b)
    (fun n => Int.rec (motive := fun _ => Bool) (fun _ => true) (fun m => Nat.ble (Nat.succ m) n) b) a

theorem ibeq_iff (a b : Int) : ibeq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [ibeq] <;> omega
theorem ible_iff (a b : Int) : ible a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [ible] <;> omega
theorem iblt_iff (a b : Int) : iblt a b = true ↔ a < b := by
  cases a <;> cases b <;> simp [iblt] <;> omega

theorem ite_of_iff {p : Prop} {b : Bool} (h : b = true ↔ p) {i : Decidable p} (x y : α) :
    @ite _ p i x y = cond' b x y := by
  cases b <;> simp at h <;> simp [h, cond']
theorem dec_of_iff {p : Prop} {b : Bool} (h : b = true ↔ p) {i : Decidable p} : @decide p i = b := by
  cases b <;> simp at h <;> simp [h]

theorem ite_ieq (a b : Int) {i : Decidable (a = b)} (x y : α) : @ite _ (a = b) i x y = cond' (ibeq a b) x y := ite_of_iff (ibeq_iff a b) x y
theorem ite_ile (a b : Int) {i : Decidable (a ≤ b)} (x y : α) : @ite _ (a ≤ b) i x y = cond' (ible a b) x y := ite_of_iff (ible_iff a b) x y
theorem ite_ilt (a b : Int) {i : Decidable (a < b)} (x y : α) : @ite _ (a < b) i x y = cond' (iblt a b) x y := ite_of_iff (iblt_iff a b) x y
theorem ite_ige (a b : Int) {i : Decidable (a ≥ b)} (x y : α) : @ite _ (a ≥ b) i x y = cond' (ible b a) x y := ite_of_iff (ible_iff b a) x y
theorem ite_igt (a b : Int) {i : Decidable (a > b)} (x y : α) : @ite _ (a > b) i x y = cond' (iblt b a) x y := ite_of_iff (iblt_iff b a) x y
theorem dec_ieq (a b : Int) {i : Decidable (a = b)} : @decide (a = b) i = ibeq a b := dec_of_iff (ibeq_iff a b)
theorem dec_ile (a b : Int) {i : Decidable (a ≤ b)} : @decide (a ≤ b) i = ible a b := dec_of_iff (ible_iff a b)
theorem dec_ilt (a b : Int) {i : Decidable (a < b)} : @decide (a < b) i = iblt a b := dec_of_iff (iblt_iff a b)
theorem dec_ige (a b : Int) {i : Decidable (a ≥ b)} : @decide (a ≥ b) i = ible b a := dec_of_iff (ible_iff b a)
theorem dec_igt (a b : Int) {i : Decidable (a > b)} : @decide (a > b) i = iblt b a := dec_of_iff (iblt_iff b a)
theorem beq_int (a b : Int) : (a == b) = ibeq a b := by
  rw [show (a == b) = decide (a = b) from rfl, dec_ieq]

theorem nbeq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b := by simp
theorem nble_iff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := by simp
theorem nblt_iff (a b : Nat) : Nat.ble (Nat.succ a) b = true ↔ a < b := by simp; omega
theorem ite_neq (a b : Nat) {i : Decidable (a = b)} (x y : α) : @ite _ (a = b) i x y = cond' (Nat.beq a b) x y := ite_of_iff (nbeq_iff a b) x y
theorem ite_nle (a b : Nat) {i : Decidable (a ≤ b)} (x y : α) : @ite _ (a ≤ b) i x y = cond' (Nat.ble a b) x y := ite_of_iff (nble_iff a b) x y
theorem ite_nlt (a b : Nat) {i : Decidable (a < b)} (x y : α) : @ite _ (a < b) i x y = cond' (Nat.ble (Nat.succ a) b) x y := ite_of_iff (nblt_iff a b) x y
theorem ite_nge (a b : Nat) {i : Decidable (a ≥ b)} (x y : α) : @ite _ (a ≥ b) i x y = cond' (Nat.ble b a) x y := ite_of_iff (nble_iff b a) x y
theorem ite_ngt (a b : Nat) {i : Decidable (a > b)} (x y : α) : @ite _ (a > b) i x y = cond' (Nat.ble (Nat.succ b) a) x y := ite_of_iff (nblt_iff b a) x y
theorem dec_neq (a b : Nat) {i : Decidable (a = b)} : @decide (a = b) i = Nat.beq a b := dec_of_iff (nbeq_iff a b)
theorem dec_nle (a b : Nat) {i : Decidable (a ≤ b)} : @decide (a ≤ b) i = Nat.ble a b := dec_of_iff (nble_iff a b)
theorem dec_nlt (a b : Nat) {i : Decidable (a < b)} : @decide (a < b) i = Nat.ble (Nat.succ a) b := dec_of_iff (nblt_iff a b)
theorem dec_nge (a b : Nat) {i : Decidable (a ≥ b)} : @decide (a ≥ b) i = Nat.ble b a := dec_of_iff (nble_iff b a)
theorem dec_ngt (a b : Nat) {i : Decidable (a > b)} : @decide (a > b) i = Nat.ble (Nat.succ b) a := dec_of_iff (nblt_iff b a)
theorem beq_nat (a b : Nat) : (a == b) = Nat.beq a b := by
  rw [show (a == b) = decide (a = b) by simp [BEq.beq], dec_neq]
theorem and_eq (a b : Bool) : (a && b) = cond' a b false := by cases a <;> rfl
theorem or_eq (a b : Bool) : (a || b) = cond' a true b := by cases a <;> rfl
theorem not_eq (a : Bool) : (!a) = cond' a false true := by cases a <;> rfl
theorem bne_eq [BEq α] (a b : α) : (a != b) = cond' (a == b) false true := by
  unfold bne; exact not_eq _
theorem beq_bool (a b : Bool) : (a == b) = cond' a b (cond' b false true) := by cases a <;> cases b <;> rfl
theorem dec_bool (b : Bool) {i : Decidable (b = true)} : @decide (b = true) i = b := dec_of_iff Iff.rfl
theorem dec_beqb (a b : Bool) {i : Decidable (a = b)} : @decide (a = b) i = cond' a b (cond' b false true) := by
  cases a <;> cases b <;> simp

/-! ### Integers -/

@[reducible] noncomputable def subNN (m n : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) (Int.ofNat (Nat.sub m n)) (fun k _ => Int.negSucc k) (Nat.sub n m)
noncomputable def iadd (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (Nat.add m n)) (fun n => subNN m (Nat.succ n)) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => subNN n (Nat.succ m)) (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a
noncomputable def isub (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => subNN m n) (fun n => Int.ofNat (Nat.add m (Nat.succ n))) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.negSucc (Nat.add m n)) (fun n => subNN n m) b) a
theorem subNN_eq (m n : Nat) : subNN m n = (m : Int) - n := by
  unfold subNN
  cases h : Nat.sub n m with
  | zero => have : n - m = 0 := h; show ((m - n : Nat) : Int) = _; omega
  | succ k => have : n - m = k + 1 := h; show Int.negSucc k = _; omega
theorem add_int (a b : Int) : a + b = iadd a b := by
  cases a <;> cases b <;> simp only [iadd, subNN_eq] <;> simp <;> omega
theorem sub_int (a b : Int) : a - b = isub a b := by
  cases a <;> cases b <;> simp only [isub, subNN_eq] <;> (try simp) <;> omega
noncomputable def itoNat (a : Int) : Nat := Int.rec (motive := fun _ => Nat) (fun n => n) (fun _ => Nat.zero) a
theorem toNat_eq (a : Int) : a.toNat = itoNat a := by cases a <;> rfl
noncomputable def imin (a b : Int) : Int := cnd% Int (ible a b) a b
theorem min_int (a b : Int) : min a b = imin a b := by
  show (if a ≤ b then a else b) = _
  rw [ite_ile]; rfl

/-! ### Lists -/

noncomputable def lapp (l r : List α) : List α := List.rec (motive := fun _ => List α) r (fun x _ ih => x :: ih) l
theorem append_eq (l r : List α) : l ++ r = lapp l r := by
  induction l with | nil => rfl | cons x xs ih => rw [List.cons_append, ih]; rfl
noncomputable def llen (l : List α) : Nat := List.rec (motive := fun _ => Nat) Nat.zero (fun _ _ ih => Nat.succ ih) l
theorem length_eq (l : List α) : l.length = llen l := by
  induction l with | nil => rfl | cons x xs ih => rw [List.length_cons, ih]; rfl
noncomputable def lget (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none)
    (fun x _ ih n => Nat.rec (motive := fun _ => Option α) (some x) (fun m _ => ih m) n) l
theorem get?_eq (l : List α) (n : Nat) : l[n]? = lget l n := by
  induction l generalizing n with
  | nil => simp [lget]
  | cons x xs ih => cases n with | zero => rfl | succ n => rw [List.getElem?_cons_succ, ih]; rfl
noncomputable def lgetD (l : List α) (d : α) : Nat → α :=
  List.rec (motive := fun _ => Nat → α) (fun _ => d)
    (fun x _ ih n => Nat.rec (motive := fun _ => α) x (fun m _ => ih m) n) l
theorem getD_eq (l : List α) (n : Nat) (d : α) : l.getD n d = lgetD l d n := by
  induction l generalizing n with
  | nil => simp [lgetD]
  | cons x xs ih => cases n with | zero => rfl | succ n => rw [List.getD_cons_succ, ih]; rfl
noncomputable def lset (l : List α) (v : α) : Nat → List α :=
  List.rec (motive := fun _ => Nat → List α) (fun _ => [])
    (fun x xs ih n => Nat.rec (motive := fun _ => List α) (v :: xs) (fun m _ => x :: ih m) n) l
theorem set_eq (l : List α) (n : Nat) (v : α) : l.set n v = lset l v n := by
  induction l generalizing n with
  | nil => rfl
  | cons x xs ih => cases n with | zero => rfl | succ n => rw [List.set_cons_succ, ih]; rfl
noncomputable def lmap (f : α → β) (l : List α) : List β :=
  List.rec (motive := fun _ => List β) [] (fun x _ ih => f x :: ih) l
theorem map_eq (f : α → β) (l : List α) : l.map f = lmap f l := by
  induction l with | nil => rfl | cons x xs ih => rw [List.map_cons, ih]; rfl
noncomputable def lfilter (f : α → Bool) (l : List α) : List α :=
  List.rec (motive := fun _ => List α) [] (fun x _ ih => cnd% (List α) (f x) (x :: ih) ih) l
theorem filter_eq (f : α → Bool) (l : List α) : l.filter f = lfilter f l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show _ = cond' (f x) (x :: lfilter f xs) (lfilter f xs)
    rw [List.filter_cons, ih, ite_bool]
noncomputable def lfilterMap (f : α → Option β) (l : List α) : List β :=
  List.rec (motive := fun _ => List β) []
    (fun x _ ih => Option.rec (motive := fun _ => List β) ih (fun y => y :: ih) (f x)) l
theorem filterMap_eq (f : α → Option β) (l : List α) : l.filterMap f = lfilterMap f l := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.filterMap_cons, ih]; show _ = Option.rec (motive := fun _ => List β) _ _ (f x); cases f x <;> rfl
noncomputable def lflatMap (f : α → List β) (l : List α) : List β :=
  List.rec (motive := fun _ => List β) [] (fun x _ ih => lapp (f x) ih) l
theorem flatMap_eq (f : α → List β) (l : List α) : l.flatMap f = lflatMap f l := by
  induction l with | nil => rfl | cons x xs ih => rw [List.flatMap_cons, ih, append_eq]; rfl
noncomputable def lfoldl (f : β → α → β) (l : List α) : β → β :=
  List.rec (motive := fun _ => β → β) (fun b => b) (fun x _ ih b => ih (f b x)) l
theorem foldl_eq (f : β → α → β) (b : β) (l : List α) : l.foldl f b = lfoldl f l b := by
  induction l generalizing b with | nil => rfl | cons x xs ih => rw [List.foldl_cons, ih]; rfl
noncomputable def lfoldr (f : α → β → β) (b : β) (l : List α) : β :=
  List.rec (motive := fun _ => β) b (fun x _ ih => f x ih) l
theorem foldr_eq (f : α → β → β) (b : β) (l : List α) : l.foldr f b = lfoldr f b l := by
  induction l with | nil => rfl | cons x xs ih => rw [List.foldr_cons, ih]; rfl
noncomputable def lall (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => cnd% Bool (f x) ih false) l
theorem all_eq (f : α → Bool) (l : List α) : l.all f = lall f l := by
  induction l with | nil => rfl | cons x xs ih => rw [List.all_cons, ih, and_eq]; rfl
noncomputable def lany (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => cnd% Bool (f x) true ih) l
theorem any_eq (f : α → Bool) (l : List α) : l.any f = lany f l := by
  induction l with | nil => rfl | cons x xs ih => rw [List.any_cons, ih, or_eq]; rfl
noncomputable def limem (a : Int) (l : List Int) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => cnd% Bool (ibeq a x) true ih) l
theorem contains_eq (l : List Int) (a : Int) : l.contains a = limem a l := by
  induction l with | nil => rfl | cons x xs ih => rw [List.contains_cons, ih, or_eq, beq_int]; rfl
theorem elem_eq (l : List Int) (a : Int) : List.elem a l = limem a l := contains_eq l a
noncomputable def lrev (l : List α) : List α → List α :=
  List.rec (motive := fun _ => List α → List α) (fun r => r) (fun x _ ih r => ih (x :: r)) l
theorem reverse_eq (l : List α) : l.reverse = lrev l [] := by
  have : ∀ l r : List α, l.reverse ++ r = lrev l r := by
    intro l; induction l with
    | nil => intro r; rfl
    | cons x xs ih => intro r; rw [List.reverse_cons, List.append_assoc]; exact ih _
  simpa using this l []
noncomputable def llast (l : List α) : Option α :=
  List.rec (motive := fun _ => Option α) none
    (fun x xs ih => List.rec (motive := fun _ => Option α) (some x) (fun _ _ _ => ih) xs) l
theorem getLast?_eq (l : List α) : l.getLast? = llast l := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases xs with | nil => rfl | cons y ys => rw [List.getLast?_cons_cons, ih]; rfl
noncomputable def linit (l : List α) : List α :=
  List.rec (motive := fun _ => List α) []
    (fun x xs ih => List.rec (motive := fun _ => List α) [] (fun _ _ _ => x :: ih) xs) l
theorem dropLast_eq (l : List α) : l.dropLast = linit l := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases xs with | nil => rfl | cons y ys => rw [List.dropLast_cons_cons, ih]; rfl
noncomputable def lnil (l : List α) : Bool := List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) l
theorem isEmpty_eq (l : List α) : l.isEmpty = lnil l := by cases l <;> rfl
noncomputable def lrepl (n : Nat) (a : α) : List α := Nat.rec (motive := fun _ => List α) [] (fun _ ih => a :: ih) n
theorem replicate_eq (n : Nat) (a : α) : List.replicate n a = lrepl n a := by
  induction n with | zero => rfl | succ n ih => rw [List.replicate_succ, ih]; rfl
noncomputable def lrange' (n : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun _ ih s => s :: ih (Nat.succ s)) n
theorem range_eq (n : Nat) : List.range n = lrange' n Nat.zero := by
  have : ∀ n s, List.range' s n = lrange' n s := by
    intro n; induction n with
    | zero => intro s; rfl
    | succ n ih => intro s; rw [List.range'_succ, ih]; rfl
  rw [List.range_eq_range', this]
noncomputable def ltake (l : List α) : Nat → List α :=
  List.rec (motive := fun _ => Nat → List α) (fun _ => [])
    (fun x _ ih n => Nat.rec (motive := fun _ => List α) [] (fun m _ => x :: ih m) n) l
theorem take_eq (n : Nat) (l : List α) : l.take n = ltake l n := by
  induction l generalizing n with
  | nil => simp [ltake]
  | cons x xs ih => cases n with | zero => rfl | succ n => rw [List.take_succ_cons, ih]; rfl
noncomputable def ldrop (l : List α) : Nat → List α :=
  List.rec (motive := fun _ => Nat → List α) (fun _ => [])
    (fun x xs ih n => Nat.rec (motive := fun _ => List α) (x :: xs) (fun m _ => ih m) n) l
theorem drop_eq (n : Nat) (l : List α) : l.drop n = ldrop l n := by
  induction l generalizing n with
  | nil => simp [ldrop]
  | cons x xs ih => cases n with | zero => rfl | succ n => rw [List.drop_succ_cons, ih]; rfl
noncomputable def lzip (l : List α) : List β → List (α × β) :=
  List.rec (motive := fun _ => List β → List (α × β)) (fun _ => [])
    (fun x _ ih r => List.rec (motive := fun _ => List (α × β)) [] (fun y ys _ => (x, y) :: ih ys) r) l
theorem zip_eq (l : List α) (r : List β) : l.zip r = lzip l r := by
  induction l generalizing r with
  | nil => cases r <;> rfl
  | cons x xs ih => cases r with | nil => rfl | cons y ys => rw [List.zip_cons_cons, ih]; rfl
noncomputable def lfindIdx (f : α → Bool) (l : List α) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun x _ ih n => cnd% (Option Nat) (f x) (some n) (ih (Nat.succ n))) l
theorem findIdx?_eq (f : α → Bool) (l : List α) : l.findIdx? f = lfindIdx f l Nat.zero := by
  have : ∀ (l : List α) n, List.findIdx?.go f l n = lfindIdx f l n := by
    intro l; induction l with
    | nil => intro n; rfl
    | cons x xs ih => intro n; rw [List.findIdx?.go, ih, ite_bool]; rfl
  exact this l 0
noncomputable def llookup (a : Int) (l : List (Int × β)) : Option β :=
  List.rec (motive := fun _ => Option β) none (fun x _ ih => cnd% (Option β) (ibeq a x.1) (some x.2) ih) l
theorem lookup_eq (a : Int) (l : List (Int × β)) : l.lookup a = llookup a l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    rw [List.lookup_cons, ih, beq_int]
    show _ = cond' (ibeq a k) (some v) (llookup a xs)
    cases ibeq a k <;> rfl
noncomputable def lfind (f : α → Bool) (l : List α) : Option α :=
  List.rec (motive := fun _ => Option α) none (fun x _ ih => cnd% (Option α) (f x) (some x) ih) l
theorem find?_eq (f : α → Bool) (l : List α) : l.find? f = lfind f l := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.find?_cons, ih]; show _ = cond' (f x) _ _; cases f x <;> rfl
noncomputable def lbeq (f : α → α → Bool) (l : List α) : List α → Bool :=
  List.rec (motive := fun _ => List α → Bool) lnil
    (fun x _ ih r => List.rec (motive := fun _ => Bool) false (fun y ys _ => cnd% Bool (f x y) (ih ys) false) r) l
theorem lbeq_eq [BEq α] (l r : List α) : (l == r) = lbeq (fun a b => a == b) l r := by
  induction l generalizing r with
  | nil => cases r <;> rfl
  | cons x xs ih =>
    cases r with
    | nil => rfl
    | cons y ys => rw [List.cons_beq_cons, ih, and_eq]; rfl

/-! ### `Except` loops -/

variable {ε σ : Type _}
noncomputable def lfoldlM (f : β → α → Except ε β) (l : List α) : β → Except ε β :=
  List.rec (motive := fun _ => β → Except ε β) (fun b => .ok b)
    (fun x _ ih b => Except.rec (motive := fun _ => Except ε β) (fun e => .error e) (fun b => ih b) (f b x)) l
theorem foldlM_eq (f : β → α → Except ε β) (b : β) (l : List α) : l.foldlM f b = lfoldlM f l b := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons]
    show _ = Except.rec (motive := fun _ => Except ε β) _ _ (f b x)
    cases f b x with | error e => rfl | ok b => exact ih b
noncomputable def lmapM (f : α → Except ε β) (l : List α) : Except ε (List β) :=
  List.rec (motive := fun _ => Except ε (List β)) (.ok [])
    (fun x _ ih => Except.rec (motive := fun _ => Except ε (List β)) (fun e => .error e)
      (fun y => Except.rec (motive := fun _ => Except ε (List β)) (fun e => .error e) (fun ys => .ok (y :: ys)) ih)
      (f x)) l
theorem mapM_eq (f : α → Except ε β) (l : List α) : l.mapM f = lmapM f l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, ih]
    show _ = Except.rec (motive := fun _ => Except ε (List β)) _ _ (f x)
    cases f x with
    | error e => rfl
    | ok y =>
      show _ = Except.rec (motive := fun _ => Except ε (List β)) (fun e => .error e) (fun ys => .ok (y :: ys)) (lmapM f xs)
      show (do let ys ← lmapM f xs; pure (y :: ys)) = _
      cases lmapM f xs <;> rfl
noncomputable def lforIn (f : α → β → Except ε (ForInStep β)) (l : List α) : β → Except ε β :=
  List.rec (motive := fun _ => β → Except ε β) (fun b => .ok b)
    (fun x _ ih b => Except.rec (motive := fun _ => Except ε β) (fun e => .error e)
      (fun r => ForInStep.rec (motive := fun _ => Except ε β) (fun b => .ok b) (fun b => ih b) r) (f x b)) l
theorem forIn_eq (f : α → β → Except ε (ForInStep β)) (b : β) (l : List α) :
    forIn l b f = lforIn f l b := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    show _ = Except.rec (motive := fun _ => Except ε β) _ _ (f x b)
    cases f x b with
    | error e => rfl
    | ok r => cases r with | done b => rfl | yield b => exact ih b
/-- `List.mapM` in `StateT σ (Except ε)`. -/
noncomputable def lmapMS (f : α → StateT σ (Except ε) β) (l : List α) : StateT σ (Except ε) (List β) :=
  List.rec (motive := fun _ => σ → Except ε (List β × σ)) (fun s => .ok ([], s))
    (fun x _ ih s => Except.rec (motive := fun _ => Except ε (List β × σ)) (fun e => .error e)
      (fun p => Except.rec (motive := fun _ => Except ε (List β × σ)) (fun e => .error e)
        (fun q => .ok (p.1 :: q.1, q.2)) (ih p.2)) (f x s)) l
theorem mapMS_eq (f : α → StateT σ (Except ε) β) (l : List α) : l.mapM f = lmapMS f l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, ih]
    funext s
    show _ = Except.rec (motive := fun _ => Except ε (List β × σ)) _ _ (f x s)
    show Except.bind (f x s) _ = _
    cases f x s with
    | error e => rfl
    | ok p =>
      show _ = Except.rec (motive := fun _ => Except ε (List β × σ)) _ _ (lmapMS f xs p.2)
      show Except.bind (lmapMS f xs p.2) _ = _
      cases lmapMS f xs p.2 <;> rfl

noncomputable def lanyM (f : α → Except ε Bool) (l : List α) : Except ε Bool :=
  List.rec (motive := fun _ => Except ε Bool) (.ok false)
    (fun x _ ih => Except.rec (motive := fun _ => Except ε Bool) (fun e => .error e)
      (fun b => cnd% (Except ε Bool) b (.ok true) ih) (f x)) l
theorem anyM_eq (f : α → Except ε Bool) (l : List α) : l.anyM f = lanyM f l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.anyM_cons, ih]
    show _ = Except.rec (motive := fun _ => Except ε Bool) _ _ (f x)
    cases f x with | error e => rfl | ok b => cases b <;> rfl

/-! ### Arrays -/

theorem asize (a : Array α) : a.size = llen a.toList := by cases a; exact length_eq _
theorem aget? (a : Array α) (n : Nat) : a[n]? = lget a.toList n := by cases a; rw [List.getElem?_toArray]; exact get?_eq _ _
theorem agetD (a : Array α) (n : Nat) (d : α) : a.getD n d = lgetD a.toList d n := by
  cases a; rw [← getD_eq]; simp [Array.getD_eq_getD_getElem?]
theorem aget! [Inhabited α] (a : Array α) (n : Nat) : a[n]! = lgetD a.toList default n := by
  rw [← getD_eq]; cases a; simp [List.getElem!_eq_getElem?_getD]
theorem apush (a : Array α) (x : α) : a.push x = ⟨lapp a.toList [x]⟩ := by
  cases a; rw [← append_eq]; simp
theorem apop (a : Array α) : a.pop = ⟨linit a.toList⟩ := by cases a; rw [← dropLast_eq]; simp
theorem aback? (a : Array α) : a.back? = llast a.toList := by cases a; rw [← getLast?_eq]; simp
theorem aback! [Inhabited α] (a : Array α) : a.back! = Option.getD (llast a.toList) default := by
  cases a; rw [← getLast?_eq]; simp [Array.back!, List.getLast?_eq_getElem?, List.getElem!_eq_getElem?_getD]
theorem aset! (a : Array α) (n : Nat) (v : α) : a.set! n v = ⟨lset a.toList v n⟩ := by
  cases a; rw [← set_eq]; simp
theorem aappend (a b : Array α) : a ++ b = ⟨lapp a.toList b.toList⟩ := by
  cases a; cases b; rw [← append_eq]; simp
theorem amap (f : α → β) (a : Array α) : a.map f = ⟨lmap f a.toList⟩ := by cases a; rw [← map_eq]; simp
theorem afilter (f : α → Bool) (a : Array α) : a.filter f = ⟨lfilter f a.toList⟩ := by
  cases a; rw [← filter_eq]; simp
theorem afoldl (f : β → α → β) (b : β) (a : Array α) : a.foldl f b = lfoldl f a.toList b := by
  cases a; rw [← foldl_eq]; simp
theorem afoldlM (f : β → α → Except ε β) (b : β) (a : Array α) : a.foldlM f b = lfoldlM f a.toList b := by
  cases a; rw [← foldlM_eq]; simp
theorem amapM (f : α → Except ε β) (a : Array α) :
    a.mapM f = Except.rec (motive := fun _ => Except ε (Array β)) (fun e => .error e) (fun l => .ok ⟨l⟩) (lmapM f a.toList) := by
  cases a with | mk l =>
  rw [← mapM_eq, List.mapM_toArray]
  show _ = Except.rec (motive := fun _ => Except ε (Array β)) _ _ (List.mapM f l)
  cases List.mapM f l <;> rfl
theorem aforIn (f : α → β → Except ε (ForInStep β)) (b : β) (a : Array α) :
    forIn a b f = lforIn f a.toList b := by cases a; rw [← forIn_eq]; simp
theorem acontains (a : Array Int) (x : Int) : a.contains x = limem x a.toList := by
  cases a; rw [← contains_eq]; simp
theorem aany (f : α → Bool) (a : Array α) : a.any f = lany f a.toList := by cases a; rw [← any_eq]; simp
theorem aall (f : α → Bool) (a : Array α) : a.all f = lall f a.toList := by cases a; rw [← all_eq]; simp
theorem afindIdx? (f : α → Bool) (a : Array α) : a.findIdx? f = lfindIdx f a.toList Nat.zero := by
  cases a; rw [← findIdx?_eq]; simp
theorem areplicate (n : Nat) (x : α) : Array.replicate n x = ⟨lrepl n x⟩ := by
  rw [← replicate_eq]; simp
theorem arange (n : Nat) : Array.range n = ⟨lrange' n Nat.zero⟩ := by rw [← range_eq]; simp
theorem aextract (a : Array α) (i j : Nat) : a.extract i j = ⟨ltake (ldrop a.toList i) (Nat.sub j i)⟩ := by
  cases a; rw [← take_eq, ← drop_eq]; simp [List.extract_eq_take_drop]
theorem aisEmpty (a : Array α) : a.isEmpty = lnil a.toList := by cases a with | mk l => rw [← isEmpty_eq]; cases l <;> simp
theorem areverse (a : Array α) : a.reverse = ⟨lrev a.toList []⟩ := by cases a; rw [← reverse_eq]; simp
theorem abeq [BEq α] (a b : Array α) : (a == b) = lbeq (fun x y => x == y) a.toList b.toList := by
  cases a; cases b; rw [← lbeq_eq]; simp
noncomputable def lerase (l : List α) : Nat → List α :=
  List.rec (motive := fun _ => Nat → List α) (fun _ => [])
    (fun x xs ih n => Nat.rec (motive := fun _ => List α) xs (fun m _ => x :: ih m) n) l
theorem eraseIdx_eq (l : List α) (n : Nat) : l.eraseIdx n = lerase l n := by
  induction l generalizing n with
  | nil => rfl
  | cons x xs ih => cases n with | zero => rfl | succ n => rw [List.eraseIdx_cons_succ, ih]; rfl
theorem aerase (a : Array α) (n : Nat) : a.eraseIdxIfInBounds n = ⟨lerase a.toList n⟩ := by
  cases a; rw [← eraseIdx_eq]; simp
theorem lbeq_eq' [BEq α] (l r : List α) : List.beq l r = lbeq (fun a b => a == b) l r := lbeq_eq l r

/-! `simp` rewrites the bound `a.size` of a loop before the loop. -/
theorem afoldl' (f : β → α → β) (b : β) (a : Array α) : a.foldl f b 0 (llen a.toList) = lfoldl f a.toList b := by
  rw [← asize]; exact afoldl f b a
theorem afoldlM' (f : β → α → Except ε β) (b : β) (a : Array α) : a.foldlM f b 0 (llen a.toList) = lfoldlM f a.toList b := by
  rw [← asize]; exact afoldlM f b a
theorem afilter' (f : α → Bool) (a : Array α) : a.filter f 0 (llen a.toList) = ⟨lfilter f a.toList⟩ := by
  rw [← asize]; exact afilter f a
theorem aany' (f : α → Bool) (a : Array α) : a.any f 0 (llen a.toList) = lany f a.toList := by
  rw [← asize]; exact aany f a
theorem aall' (f : α → Bool) (a : Array α) : a.all f 0 (llen a.toList) = lall f a.toList := by
  rw [← asize]; exact aall f a
theorem aextract' (a : Array α) (i : Nat) : a.extract i (llen a.toList) = ⟨ldrop a.toList i⟩ := by
  cases a; rw [← length_eq, ← drop_eq]; simp [List.take_of_length_le]

theorem ltoArray (l : List α) : l.toArray = ⟨l⟩ := rfl

theorem contains_fun (l : List Int) : List.contains l = fun a => limem a l := funext (contains_eq l)
noncomputable def lpre (f : α → α → Bool) (l : List α) : List α → Bool :=
  List.rec (motive := fun _ => List α → Bool) (fun _ => true)
    (fun x _ ih r => List.rec (motive := fun _ => Bool) false (fun y ys _ => cnd% Bool (f x y) (ih ys) false) r) l
theorem isPrefixOf_eq [BEq α] (l r : List α) : l.isPrefixOf r = lpre (fun a b => a == b) l r := by
  induction l generalizing r with
  | nil => cases r <;> rfl
  | cons x xs ih =>
    cases r with
    | nil => rfl
    | cons y ys => rw [List.isPrefixOf_cons_cons, ih, and_eq]; rfl
theorem idxOf?_eq (l : List Int) (a : Int) : l.idxOf? a = lfindIdx (fun x => ibeq x a) l Nat.zero := by
  rw [← findIdx?_eq, List.idxOf?]; simp only [beq_int]
theorem elem_fun (a : Int) : List.elem a = limem a := funext fun l => elem_eq l a

attribute [kfast] contains_fun isPrefixOf_eq idxOf?_eq elem_fun
attribute [kfast] cond_eq cond_not ite_bool ite_boolf ite_not ite_and ite_or ite_ieq ite_ile ite_ilt ite_ige ite_igt
  dec_ieq dec_ile dec_ilt dec_ige dec_igt beq_int ite_neq ite_nle ite_nlt ite_nge ite_ngt dec_neq dec_nle
  dec_nlt dec_nge dec_ngt beq_nat and_eq or_eq not_eq bne_eq beq_bool dec_bool dec_beqb add_int sub_int toNat_eq min_int
  append_eq length_eq get?_eq getD_eq set_eq map_eq filter_eq filterMap_eq flatMap_eq foldl_eq foldr_eq
  all_eq any_eq contains_eq elem_eq reverse_eq getLast?_eq dropLast_eq isEmpty_eq replicate_eq range_eq take_eq
  drop_eq zip_eq findIdx?_eq lookup_eq find?_eq lbeq_eq foldlM_eq mapM_eq forIn_eq mapMS_eq
  asize aget? agetD aget! apush apop aback? aback! aset! aappend amap afilter afoldl afoldlM amapM
  aforIn acontains aany aall afindIdx? areplicate arange aextract aisEmpty areverse abeq ltoArray
  anyM_eq eraseIdx_eq aerase lbeq_eq' afoldl' afoldlM' afilter' aany' aall' aextract'

end JuliaLean.Proofs.KernelFast

/-! ### The command -/

namespace JuliaLean.Proofs.KernelFast

/-- Library definitions that are unfolded in place. -/
def inlineList : List Name :=
  [``cond', ``dcond, ``subNN, ``Except.pure, ``Except.bind, ``Except.map, ``StateT.pure, ``StateT.bind, ``StateT.map,
   ``StateT.get, ``StateT.set, ``StateT.modifyGet, ``StateT.lift, ``StateT.run, ``StateT.run', ``Option.map, ``Option.getD,
   ``Option.isSome, ``Option.isNone, ``Option.any, ``Option.bind, ``Option.all, ``modify, ``modifyThe, ``getThe, ``get, ``Function.comp, ``id,
   ``liftM, ``monadLift, ``inferInstance, ``instHAdd, ``instHSub, ``instHMul, ``instHDiv, ``Int.toNat,
   ``ite, ``dite, ``Except.isOk, ``ExceptT.run, ``throwThe, ``Bool.toNat, ``Nat.cast, ``Unit.unit, ``Unit, ``instNatCastInt, ``Array.isEmpty, ``Functor.discard, ``Function.const, ``bne]

def isInline (n : Name) : Bool :=
  inlineList.contains n ||
  match n with
  | .str _ s => s.startsWith "_sparseCasesOn"
  | _ => false

partial def isAtomic (e : Expr) : Bool :=
  match e.consumeMData with
  | .fvar _ | .const .. | .lit _ | .bvar _ | .sort _ => true
  | .proj _ _ b => isAtomic b
  | e => (e.isAppOfArity ``Int.ofNat 1 || e.isAppOfArity ``Int.negSucc 1) && e.appArg!.isRawNatLit

/-- One definitional step at the head of `e`. -/
def step? (e : Expr) : MetaM (Option Expr) := do
  if let .mdata _ b := e then return some b
  if let .letE _ _ v b _ := e then
    if isAtomic v then return some (b.instantiate1 v)
    return none
  if let .proj _ i b := e then
    let b := b.consumeMData
    if let some (c, args) := (← isConstructorApp'? b).map (fun c => (c, b.getAppArgs)) then
      if b.isApp then return args[c.numParams + i]?
    return none
  let fn := e.getAppFn
  if !e.isApp && !e.isConst then return none
  if fn.isLambda then return some (fn.beta e.getAppArgs)
  if fn.isMData then return some (mkAppN fn.mdataExpr! e.getAppArgs)
  if fn.isLet then return none
  let .const c us := fn | return none
  let args := e.getAppArgs
  if c == ``OfNat.ofNat && args.size == 3 then
    if let some n := args[1]!.rawNatLit? then
      if args[0]!.isConstOf ``Nat then return some args[1]!
      if args[0]!.isConstOf ``Int then return some (mkApp (mkConst ``Int.ofNat) (mkRawNatLit n))
  if c == ``Neg.neg && args.size == 3 && args[0]!.isConstOf ``Int then
    if args[2]!.isAppOfArity ``Int.ofNat 1 then
      if let some (n+1) := args[2]!.appArg!.rawNatLit? then
        return some (mkApp (mkConst ``Int.negSucc) (mkRawNatLit n))
  if c == ``Int.neg && args.size == 1 then
    if args[0]!.isAppOfArity ``Int.ofNat 1 then
      if let some (n+1) := args[0]!.appArg!.rawNatLit? then
        return some (mkApp (mkConst ``Int.negSucc) (mkRawNatLit n))
  let env ← getEnv
  if (← isMatcher c) || isCasesOnRecursor env c || isInline c then
    let info ← getConstInfo c
    if args.size < info.type.getForallArity && !(isInline c && args.size > 0) then
      return none
    return some ((info.instantiateValueLevelParams! us).beta args)
  if let some pi ← getProjectionFnInfo? c then
    if args.size > pi.numParams then
      let s := args[pi.numParams]!
      if pi.fromClass then
        let s' ← withTransparency .instances (whnf s)
        if let some ctor ← isConstructorApp'? s' then
          let fld := s'.getAppArgs[ctor.numParams + pi.i]!
          return some (fld.beta (args.extract (pi.numParams + 1) args.size))
        return none
      else
        return some (mkAppN (.proj pi.ctorName.getPrefix pi.i s) (args.extract (pi.numParams + 1) args.size))
  if let some (.recInfo ri) := env.find? c then
    if args.size > ri.getMajorIdx then
      let major := args[ri.getMajorIdx]!.consumeMData
      if (← isConstructorApp'? major).isSome && !major.isRawNatLit then
        let e' ← whnfCore e
        if e' != e then return some e'
  return none

partial def headSteps (e : Expr) : MetaM Expr := do
  match ← step? e with
  | some e' => headSteps e'
  | none => return e

/-- Definitional clean-up everywhere in `e`. -/
def expand (e : Expr) : MetaM Expr := do
  let once (e : Expr) : MetaM Expr := do
    Meta.transform (← instantiateMVars e)
      (pre := fun e => do
        let e' ← headSteps e
        return .continue e')
      (post := fun e => do
        let e' ← headSteps e
        if e' == e then return .done e else return .visit e')
  let mut e := e
  for _ in [0:4] do
    let e' ← once e
    if e' == e then break
    e := e'
  return e

def simpK (e : Expr) : MetaM (Expr × Option Expr) := do
  let some ext ← getSimpExtension? `kfast | throwError "no simp set"
  let thms ← ext.getTheorems
  let cfg : Simp.Config := {
    zeta := false, zetaUnused := false, zetaHave := false, iota := false
    proj := false, maxSteps := 1000000, letToHave := false }
  let ctx ← Simp.mkContext (config := cfg)
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← Meta.simp e ctx
  return (r.expr, r.proof?)

/-- Rewrite and clean up `e`; the proof is of `e = result`. -/
def process (e : Expr) : MetaM (Expr × Expr) := do
  -- `simp` does not rewrite under a `let` with a dependent body, such as `let p : Prop := _`.
  let mut cur ← Core.transform e (pre := fun e => match e with
    | .letE _ (.sort _) v b _ => return .visit (b.instantiate1 v)
    | _ => return .continue)
  let mut pf ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e cur)
  for _ in [0:4] do
    let (e1, p1) ← simpK cur
    if let some p := p1 then pf ← mkEqTrans pf p
    let e2 ← expand e1
    pf ← mkExpectedTypeHint pf (← mkEq e e2)
    if e2 == cur then break
    cur := e2
  return (cur, pf)

def addThm (n : Name) (lvls : List Name) (type value : Expr) : MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  addDecl (.thmDecl { name := n, levelParams := lvls, type, value })

def addFast (f : Name) (lvls : List Name) (type value : Expr) : MetaM Name := do
  let n := f ++ `kfast
  addDecl (.defnDecl { name := n, levelParams := lvls, type, value := ← instantiateMVars value, hints := .regular 1000, safety := .safe })
  setIrreducibleAttribute n
  return n

def finish (f : Name) (lvls : List Name) (type : Expr) (xs : Array Expr) (pf : Expr) : MetaM Unit := do
  let us := lvls.map mkLevelParam
  let mut pf := pf
  for x in xs.reverse do
    pf ← mkFunExt (← mkLambdaFVars #[x] pf)
  let n := f ++ `kfast_eq
  addThm n lvls (← mkEq (mkConst f us) (mkConst (f ++ `kfast) us)) pf
  let _ := type
  let some ext ← getSimpExtension? `kfast | throwError "no simp set"
  addSimpTheorem ext n true false .global 1000

def fastNonrec (f : Name) : MetaM Unit := do
  let info ← getConstInfoDefn f
  let us := info.levelParams.map mkLevelParam
  lambdaTelescope info.value fun xs b => do
    let (b', p) ← process b
    let n ← addFast f info.levelParams info.type (← mkLambdaFVars xs b')
    let p ← mkExpectedTypeHint p (← mkEq (mkAppN (mkConst f us) xs) (mkAppN (mkConst n us) xs))
    finish f info.levelParams info.type xs p

/-- The argument lists of the calls of `f` with `n` arguments in `e`. -/
partial def callsOf (f : Name) (n : Nat) (e : Expr) (acc : Array (Array Expr) := #[]) : Array (Array Expr) :=
  let acc := if e.isAppOf f && e.getAppNumArgs == n then acc.push e.getAppArgs else acc
  match e with
  | .app a b => callsOf f n b (callsOf f n a acc)
  | .lam _ t b _ | .forallE _ t b _ => callsOf f n b (callsOf f n t acc)
  | .letE _ t v b _ => callsOf f n b (callsOf f n v (callsOf f n t acc))
  | .mdata _ b | .proj _ _ b => callsOf f n b acc
  | _ => acc

def fastRec (f : Name) (recPos : Nat) : MetaM Unit := do
  let info ← getConstInfoDefn f
  let us := info.levelParams.map mkLevelParam
  let some eqn ← getUnfoldEqnFor? f (nonRec := true) | throwError "no equation for {f}"
  let eqnInfo ← getConstInfo eqn
  forallTelescope eqnInfo.type fun xs eqTy => do
    let some (_, _, rhs) := eqTy.eq? | throwError "bad equation"
    let r := xs[recPos]!
    let rTy ← whnf (← inferType r)
    let mut fixed := (Array.replicate xs.size true).set! recPos false
    let calls := callsOf f xs.size rhs
    for args in calls do
      for j in [0:xs.size] do
        if args[j]! != xs[j]! then fixed := fixed.set! j false
    let ys := (Array.range xs.size).filterMap fun j => if fixed[j]! || j == recPos then none else some xs[j]!
    let resTy := (← inferType (mkAppN (mkConst f us) xs))
    let motTy ← mkForallFVars ys resTy
    let v ← getLevel motTy
    let fastC := mkConst (f ++ `kfast) us
    let callAt (g : Expr) (k : Expr) : Expr := mkAppN g (xs.map fun x => if x == r then k else x)
    let caseOf (ctor : Expr) : MetaM (Expr × Expr) := do
      let rhs' := rhs.replaceFVar r ctor
      let (b, p) ← process rhs'
      let e := mkAppN (mkConst eqn us) (xs.map fun x => if x == r then ctor else x)
      return (b, ← mkEqTrans e p)
    let abstractRec (b k ih : Expr) : MetaM Expr := do
      let b' := b.replace fun e =>
        if e.isAppOf f && e.getAppNumArgs == xs.size && e.getAppArgs[recPos]! == k then
          some (mkAppN ih ((Array.range xs.size).filterMap fun j => if fixed[j]! || j == recPos then none else some (e.getAppArgs[j]!)))
        else none
      -- nested calls inside arguments
      if b'.find? (·.isConstOf f) |>.isSome then throwError "recursive call left in {f}: {b'}"
      return b'
    let stepPf (b' ih k IH : Expr) : MetaM Expr := do
      let fn ← mkLambdaFVars #[ih] b'
      let mut h := mkAppN IH ys
      for y in ys.reverse do h ← mkFunExt (← mkLambdaFVars #[y] h)
      let _ := k
      mkCongrArg fn h
    let goalAt (k : Expr) : MetaM Expr := do mkForallFVars ys (← mkEq (callAt (mkConst f us) k) (callAt fastC k))
    if rTy.isConstOf ``Nat then
      let (b0, p0) ← caseOf (mkConst ``Nat.zero)
      withLocalDeclD `k (mkConst ``Nat) fun k => do
      withLocalDeclD `ih motTy fun ih => do
        let (b1, p1) ← caseOf (mkApp (mkConst ``Nat.succ) k)
        let b1' ← abstractRec b1 k ih
        let val := mkAppN (mkApp4 (mkConst ``Nat.rec [v]) (.lam `x (mkConst ``Nat) motTy .default)
          (← mkLambdaFVars ys b0) (← mkLambdaFVars #[k, ih] (← mkLambdaFVars ys b1')) r) ys
        discard <| addFast f info.levelParams info.type (← mkLambdaFVars xs val)
        withLocalDeclD `IH (← goalAt k) fun IH => do
          let q ← stepPf b1' ih k IH
          let pstep ← mkExpectedTypeHint (← mkEqTrans p1 q) (← mkEq (callAt (mkConst f us) (mkApp (mkConst ``Nat.succ) k)) (callAt fastC (mkApp (mkConst ``Nat.succ) k)))
          let pbase ← mkExpectedTypeHint p0 (← mkEq (callAt (mkConst f us) (mkConst ``Nat.zero)) (callAt fastC (mkConst ``Nat.zero)))
          let mot ← mkLambdaFVars #[r] (← goalAt r)
          let pf := mkAppN (mkApp4 (mkConst ``Nat.rec [Level.zero]) mot (← mkLambdaFVars ys pbase)
            (← mkLambdaFVars #[k, IH] (← mkLambdaFVars ys pstep)) r) ys
          finish f info.levelParams info.type xs pf
    else if rTy.isAppOfArity ``List 1 then
      let α := rTy.appArg!
      let .const _ [ul] := rTy.appFn! | throwError "list"
      let nil := mkApp (mkConst ``List.nil [ul]) α
      let (b0, p0) ← caseOf nil
      withLocalDeclD `x α fun x => do
      withLocalDeclD `k rTy fun k => do
      withLocalDeclD `ih motTy fun ih => do
        let cons := mkApp3 (mkConst ``List.cons [ul]) α x k
        let (b1, p1) ← caseOf cons
        let b1' ← abstractRec b1 k ih
        let val := mkAppN (mkApp5 (mkConst ``List.rec [v, ul]) α (.lam `x rTy motTy .default)
          (← mkLambdaFVars ys b0) (← mkLambdaFVars #[x, k, ih] (← mkLambdaFVars ys b1')) r) ys
        discard <| addFast f info.levelParams info.type (← mkLambdaFVars xs val)
        withLocalDeclD `IH (← goalAt k) fun IH => do
          let q ← stepPf b1' ih k IH
          let pstep ← mkExpectedTypeHint (← mkEqTrans p1 q) (← mkEq (callAt (mkConst f us) cons) (callAt fastC cons))
          let pbase ← mkExpectedTypeHint p0 (← mkEq (callAt (mkConst f us) nil) (callAt fastC nil))
          let mot ← mkLambdaFVars #[r] (← goalAt r)
          let pf := mkAppN (mkApp5 (mkConst ``List.rec [Level.zero, ul]) α mot (← mkLambdaFVars ys pbase)
            (← mkLambdaFVars #[x, k, IH] (← mkLambdaFVars ys pstep)) r) ys
          finish f info.levelParams info.type xs pf
    else throwError "{f}: recursion on {rTy}"

syntax (name := kernelFast) "kernel_fast " ident+ : command

elab_rules : command
  | `(kernel_fast $ids*) => do
    for id in ids do
      liftTermElabM do
        let f ← realizeGlobalConstNoOverloadWithInfo id
        withRef id <| withOptions (fun o => (o.setBool `pp.match false)) do
          if let some i := Structural.eqnInfoExt.find? (← getEnv) f then
            fastRec f i.recArgPos
          else fastNonrec f

end JuliaLean.Proofs.KernelFast

/-- `decide +kernel` on the `kfast` version of the goal. -/
macro "fast_decide" : tactic => `(tactic| (simp only [kfast]; decide +kernel))
