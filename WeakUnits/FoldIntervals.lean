module
public import WeakUnits.AssemblyCriterion

@[expose] public section

/-! # Composing an arbitrary array of assigned factors on an interval -/
namespace WeakUnits.Interval
open Cutting Pasting Theta
variable {C : Type} {A : Category C} {n m : Nat}

namespace Chain
variable (p : Chain A n)

/-- A total function of the proposed labels. Its interpretation as
composition will only be used when the endpoints match. -/
def fold (i : Nat) (a : i ≤ n) (v : Fin n → C) : (j : Nat) → j ≤ n → C
  | 0,_ => A.unit (p.vertex i a)
  | j+1,h => if i ≤ j then A.mul (fold i a v j (Nat.le_of_lt h)) (v ⟨j,h⟩)
             else A.unit (p.vertex i a)

def eval (i j : Nat) (a : i ≤ j) (b : j ≤ n) (v : Fin n → C) :=
  p.fold i (Nat.le_trans a b) v j b

theorem eval_nil (i hi) (v : Fin n → C) :
    p.eval i i (Nat.le_refl _) hi v = A.unit (p.vertex i hi) := by
  cases i with
  | zero => rfl
  | succ i => simp [eval,fold,Nat.not_succ_le_self]

theorem eval_step (i j) (a : i ≤ j) (b) (v : Fin n → C) :
    p.eval i (j+1) (Nat.le.step a) b v =
      A.mul (p.eval i j a (Nat.le_of_lt b) v) (v ⟨j,b⟩) := by
  simp only [eval,fold,ite_eq_left a]

theorem eval_eq {q : Chain A n} {v : Fin n → C} (i j a b)
    (e : p.vertex i (Nat.le_trans a b) = q.vertex i (Nat.le_trans a b))
    (g : ∀ k : Fin n, i ≤ k.val → k.val < j → v k = q.edge k) :
    p.eval i j a b v = q.part i j a b := by
  induction a with
  | refl => rw [eval_nil,e,q.vertices]
  | @step j a ih =>
    rw [eval_step p i j a b,
      ih (Nat.le_of_lt b) e (fun k s t => g k s (Nat.lt_succ_of_lt t)),
      g ⟨j,b⟩ a (Nat.lt_succ_self j)]
    exact (q.join _ j _ _ _ _).2

def all := p.eval 0 n (Nat.zero_le _) (Nat.le_refl _)

def portion (f : Arrow m n) (i : Fin m) : (Fin n → C) → C :=
  p.eval _ _ (f.mono _ _ (Nat.le_of_lt i.isLt) i.isLt (Nat.le_succ _)) (f.bound _ i.isLt)

theorem all_eq (q : Chain A n) (h : ∀ i hi, p.vertex i hi = q.vertex i hi) :
    p.all q.edge = q.total :=
  p.eval_eq _ _ _ _ (h _ _) (fun _ _ _ => rfl)

theorem portion_eq {f : Arrow m n} {i} {q : Chain A n} {v : Fin n → C}
    (h : ∀ i hi, p.vertex i hi = q.vertex i hi) (g : ∀ j, Cross f i j → v j = q.edge j) :
    p.portion f i v = (q.res f).edge i :=
  p.eval_eq _ _ _ _ (h _ _) (fun k u t => g k ⟨u,t⟩)

end Chain
end WeakUnits.Interval
