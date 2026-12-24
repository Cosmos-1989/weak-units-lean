module
public import WeakUnits.RouteExtremes

@[expose] public section

/-! # Keeping the exterior cost fixed by protecting just the two outer runs -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable (D : Widths U)

variable {α β γ δ : Sigma G}

theorem zeros_tail (a b c : List Nat) : zeros (a ++ 1 :: b) = zeros (a ++ 1 :: c) := by
  induction a with
  | nil => simp only [List.nil_append,zeros,Nat.one_ne_zero,ite_false]
  | cons x l ih =>
    simp only [List.cons_append,zeros,ih]

theorem branch_bit (u : branch D α) : bits D G α = [1] := congrArg (fun n => [n]) u

namespace Amount
variable (R : Amount G)

theorem code_apply (α : Sigma G) :
    R.code D α = silent (R.inlet α) ++ bits D G α ++ silent (R.outlet α) := rfl

def clear (l : List (Sigma G)) := ∀ a ∈ l, R.inlet a = 0 ∧ R.outlet a = 0

theorem first_zero (p : R.clear l) (a : R.inlet α = 0) (u : branch D α) :
    zeros ((l ++ α :: m).flatMap (R.code D)) = lead D (l ++ α :: m) := by
  rw [← zeros_bits,List.flatMap_append,List.flatMap_append,List.flatMap_cons,List.flatMap_cons,
    R.fixed D l p,code_apply D R α,a,branch_bit D u]
  exact zeros_tail _ (silent (R.outlet α) ++ m.flatMap (R.code D)) _

theorem last_zero (p : R.clear m) (a : R.outlet α = 0) (u : branch D α) :
    zeros (((l ++ [α]) ++ m).flatMap (R.code D)).reverse = lead D ((l ++ [α]) ++ m).reverse := by
  rw [← zeros_bits,← reverse_bits]
  simp only [List.flatMap_append,List.flatMap_singleton,List.reverse_append]
  rw [R.fixed D m p,code_apply D R α,a,branch_bit D u,List.reverse_append,List.reverse_append]
  simp only [silent,List.replicate_zero,List.reverse_nil,List.nil_append,List.reverse_singleton,
    List.cons_append]
  exact zeros_tail _ _ _

theorem protect (s : Extremes D l) (p : R.clear s.pre) (q : R.clear s.post)
    (a : R.inlet s.initial = 0) (b : R.outlet s.final = 0) :
    charge (l.flatMap (R.code D)) = cost D l := by
  have t : l = ((s.pre ++ s.initial :: s.mid) ++ [s.final]) ++ s.post := by
    apply s.eqn.trans
    simp only [List.append_assoc,List.cons_append]
  unfold charge cost
  rw [s.eqn,first_zero D R p a s.left,← s.eqn,t,last_zero D R q b s.right]

end Amount

end Paths

end
end WeakUnits.Cells.Plane
