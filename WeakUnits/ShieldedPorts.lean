module
public import WeakUnits.OrderedBoxes

@[expose] public section

/-! # Padding on unprotected ports and preservation of an optimal exterior run -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

namespace Shield
variable (D : Widths U) (x : Tile G) (α β : Sigma G) (M : Nat)

open scoped Classical

def Arm (a : Sigma G) := Earlier D x a α ∨ Earlier D x β a

def input (a : Sigma G) :=
  if Arm D x α β a ∨ a = α then 0 else if ExteriorIn D x a then 2*M else M

def output (a : Sigma G) :=
  if Arm D x α β a ∨ a = β then 0 else if ExteriorOut D x a then 2*M else M

def policy : Amount G := ⟨input D x α β M,output D x α β M⟩

theorem initial : (policy D x α β M).inlet α = 0 :=
  ite_eq_left (.inr rfl)

theorem final : (policy D x α β M).outlet β = 0 :=
  ite_eq_left (.inr rfl)

theorem arm {a : Sigma G} (h : Arm D x α β a) :
    (policy D x α β M).inlet a = 0 ∧ (policy D x α β M).outlet a = 0 :=
  ⟨ite_eq_left (.inl h),ite_eq_left (.inl h)⟩

theorem clear (h : ∀ a ∈ l, Arm D x α β a) : (policy D x α β M).clear l :=
  fun a p => arm D x α β M (h a p)

theorem unchanged (s : Extremes D l) (p : Path D x l) :
    charge (l.flatMap ((policy D x s.initial s.final M).code D)) = cost D l :=
  Amount.protect D _ s (clear _ _ _ _ _ (fun _ h => .inl (s.pred p h)))
    (clear _ _ _ _ _ (fun _ h => .inr (s.succ p h))) (initial _ _ _ _ _) (final _ _ _ _ _)

theorem protected_cost (s : Extremes D (chosen D x)) :
    Protected D x ((policy D x s.initial s.final M).code D) :=
  Nat.le_of_eq (unchanged D x M s (best D x).path)

end Shield

end Paths

end
end WeakUnits.Cells.Plane
