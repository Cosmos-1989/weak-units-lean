module
public import WeakUnits.RouteCodes

@[expose] public section

/-! # Controlling optimal routes under substitutions with prescribed branch codes -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable (D : Widths U)

variable {K : U.Ends → Type} {T : Type}

variable {f : Subst G K} {c : Code G Nat}

theorem height_image (e : Computes D c f (bits D K)) (w : SameDepth D c) (x : Tile G) :
    height D (f.act x) = height D x := by
  apply Nat.le_antisymm
  · obtain ⟨l,p,h⟩ := previous D e (best D (f.act x)).path
    have q := congrArg List.sum h
    rw [depth_sum D w,sum_bits] at q
    exact Nat.le_trans (Nat.le_of_eq q.symm) ((best D x).max p)
  obtain ⟨l,p,h⟩ := matched D e (best D x).path
  have q := congrArg List.sum h
  rw [depth_sum D w,sum_bits] at q
  exact Nat.le_trans (Nat.le_of_eq q.symm) ((best D (f.act x)).max p)

theorem price_image (e : Computes D c f (bits D K)) (w : SameDepth D c)
    (b : number D (f.act x) = number D x)
    (v : charge ((chosen D x).flatMap c) ≤ cost D (chosen D x)) :
    price D (f.act x) ≤ price D x := by
  rcases Nat.eq_zero_or_pos (number D x) with h|h
  · simp only [price,b,h,ite_true,Nat.le_refl]
  obtain ⟨l,p,t⟩ := matched D e (best D x).path
  have q := congrArg List.sum t
  rw [depth_sum D w,sum_bits] at q
  apply Nat.le_trans (price_le D (b.symm ▸ h) p
    (Nat.le_of_eq ((height_image D e w x).trans q.symm)))
  rw [← charge_bits,t,price,ite_eq_right (Nat.ne_of_gt h)]
  exact v

theorem price_exact (e : Computes D (bits D G) f (bits D K)) (b : number D (f.act x) = number D x) :
    price D (f.act x) = price D x := by
  have w : SameDepth D (bits D G) := fun _ => rfl
  apply Nat.le_antisymm (price_image D e w b (Nat.le_of_eq (charge_bits _ _)))
  rcases Nat.eq_zero_or_pos (number D x) with h|h
  · simp only [price,b,h,ite_true,Nat.le_refl]
  obtain ⟨l,p,t⟩ := previous D e (best D (f.act x)).path
  have q := congrArg List.sum t
  rw [sum_bits,sum_bits] at q
  apply Nat.le_trans (price_le D h p
    (Nat.le_of_eq ((height_image D e w x).symm.trans q.symm)))
  rw [← charge_bits,t,charge_bits,price,b,ite_eq_right (Nat.ne_of_gt h)]
  exact Nat.le_refl _


end Paths

end
end WeakUnits.Cells.Plane
