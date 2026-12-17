module
public import WeakUnits.IntervalCategory

@[expose] public section

/-! # Recovering the interval labels from the elementary arrows -/
namespace WeakUnits.Interval.Chain
open Pasting
variable {C : Type} {A : Category C} {m n k : Nat} {a : C}

def tail (p : Chain A (n+1)) : Chain A n where
  part i j u v := p.part (i+1) (j+1) (Nat.succ_le_succ u) (Nat.succ_le_succ v)
  idle _ _ := p.idle _ _
  join _ _ _ _ _ _ := p.join _ _ _ _ _ _

theorem edges_cons (p : Chain A (n+1)) : p.edges = p.edge 0 :: p.tail.edges :=
  List.ofFn_succ

theorem front (p : Chain A (n+1)) : A.Seq (p.edge 0) p.tail.total p.total :=
  p.cut 1 (Nat.succ_pos n)

def put (a : C) (p : Chain A n) : ∀ i j, i ≤ j → j ≤ n+1 → C
  | 0,0,_,_ => A.unit (A.src a)
  | 0,j+1,_,u => A.mul a (p.part 0 j (Nat.zero_le _) (Nat.le_of_succ_le_succ u))
  | _+1,0,u,_ => False.elim (Nat.not_succ_le_zero _ u)
  | i+1,j+1,h,u => p.part i j (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ u)

variable {p q : Chain A n}

theorem head_fit (h : A.dst a = A.src p.total) (i) (u : i ≤ n) :
    A.dst a = A.src (p.part 0 i (Nat.zero_le _) u) := h.trans (p.cut _ _).src

def cons (a : C) (p : Chain A n) (h : A.dst a = A.src p.total) : Chain A (n+1) where
  part := put a p
  idle i _ := by
    cases i
    · exact A.idle_unit _
    exact p.idle _ _
  join i j k ij jk hk := by
    cases i <;> cases j <;> cases k <;> try omega
    · exact (point A (A.src a) 0).cut 0 (Nat.le_refl _)
    · rename_i k
      have e := A.source (head_fit h k (Nat.le_of_succ_le_succ hk))
      have t := A.before (A.mul a (p.part 0 k (Nat.zero_le _) (Nat.le_of_succ_le_succ hk)))
      rw [e] at t
      exact t
    · rename_i j k
      exact Category.Seq.reassoc ⟨head_fit h _ _,rfl⟩
        (p.join 0 j k (Nat.zero_le _) (Nat.le_of_succ_le_succ jk) (Nat.le_of_succ_le_succ hk))
    exact p.join _ _ _ _ _ _

theorem cons_head (h : A.dst a = A.src p.total) : (cons a p h).edge 0 = a := by
  let v := p.part 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have g : A.Seq a v (cons a p h |>.edge 0) := ⟨head_fit h _ _,rfl⟩
  exact (g.right (p.idle _ _)).symm

theorem cons_edges (h : A.dst a = A.src p.total) : (cons a p h).edges = a :: p.edges := by
  rw [edges_cons,cons_head]
  rfl

theorem cons_tail (p : Chain A (n+1)) : cons (p.edge 0) p.tail p.front.1 = p := by
  apply ext
  intro i j h k
  cases i <;> cases j <;> try omega
  · have g : A.Seq (p.part 0 0 _ _) (p.edge 0) (p.edge 0) :=
      p.join 0 0 1 (Nat.le_refl _) (Nat.zero_le _) (Nat.succ_pos n)
    have w := p.idle 0 (Nat.zero_le _)
    exact (congrArg A.unit (g.1.symm.trans w.equal)).trans
      (show _ = _ from Eq.symm w)
  · rename_i j
    exact (p.join 0 1 (j+1) (Nat.zero_le _) (Nat.succ_pos j) k).2
  rfl

theorem zero_eq (p : Chain A 0) : p = point A (A.src p.total) 0 := by
  apply ext
  intro i j a b
  have m := Nat.eq_zero_of_le_zero b
  have k := Nat.eq_zero_of_le_zero (Nat.le_trans a b)
  subst i j
  exact p.idle _ _

theorem eq_edges (h : p.edges = q.edges) (g : A.src p.total = A.src q.total) : p = q := by
  induction n with
  | zero => exact (zero_eq p).trans ((congrArg (fun v => point A v 0) g).trans (zero_eq q).symm)
  | succ n ih =>
    rw [edges_cons,edges_cons] at h
    obtain ⟨u,v⟩ := List.cons.inj h
    have t := ih v (p.front.1.symm.trans ((congrArg A.dst u).trans q.front.1))
    have e {x y : C} {a b : Chain A n} {r s} (k : x = y) (m : a = b) :
        cons x a r = cons y b s := by subst_vars; rfl
    exact (cons_tail p).symm.trans ((e u t).trans (cons_tail q))

theorem eq_edge (h : ∀ i, p.edge i = q.edge i) (g : A.src p.total = A.src q.total) : p = q :=
  eq_edges (congrArg List.ofFn (funext h)) g

end WeakUnits.Interval.Chain
