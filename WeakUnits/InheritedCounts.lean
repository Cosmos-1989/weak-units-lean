module
public import WeakUnits.ProtectedSegments

@[expose] public section

/-! # Extending old occurrence weights by zero on all new letters -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel Ribbon PathCode Ribbon.Adjoin Wiring.Address
open Theta.Positive.PureSite Native.FreeSource Native.Diagram
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {x y z : Tile G} {α β γ δ : Sigma G} {i j k M : Nat}
    {p q : Alphabet.Word (two G)}
noncomputable section

namespace Padding
variable {R : Amount G} {u v w : Tile (Adjoin G)} {e : Sigma E}
    {a b c : Sigma (Adjoin G)} {d f : Bool} {h m n : Nat} {q : Piece (paths E)}

def inheritWeight (W : Weight G) : Weight (Adjoin G) where
  onGen
    | .old g => W.onGen g
    | .extra .. => 0

variable (W : Weight G)

theorem row_zero (p : Row (ink α d h) i q u) : (inheritWeight W).count u = 0 := by
  induction p with
  | single => rfl
  | cons _ _ _ k ih => rw [Weight.add _ k,ih,Nat.add_zero]; rfl

theorem sheet_zero (p : Sheet (ink α d) i q j n u) : (inheritWeight W).count u = 0 := by
  induction p with
  | one g => exact row_zero W g
  | snoc _ g r t => rw [Weight.add _ r,t,row_zero W g]

theorem inherited_box (R : Amount G) {w} (g : G w) :
    (inheritWeight W).count ((pad R).act (Tile.symbol g)) = W.onGen g := by
  obtain ⟨x,h,k⟩ := made R g
  have t : (inheritWeight W).count x = W.onGen g := by
    generalize R.inlet ⟨w,g⟩ = n at h
    cases h with
    | zero => rfl
    | add p r => rw [Weight.add _ r,sheet_zero W p,Nat.zero_add]; rfl
  generalize (pad R).act (Tile.symbol g) = y at k ⊢
  generalize R.outlet ⟨w,g⟩ = n at k
  cases k with
  | zero => exact t
  | add p r => rw [Weight.add _ r,sheet_zero W p,Nat.add_zero,t]

theorem inherited (R : Amount G) (x : Tile G) :
    (inheritWeight W).count ((pad R).act x) = W.count x :=
  (pad R).weight_image _ _ (inherited_box W R) x

theorem arm_old (R : Amount G) (h : Shield.Arm (widths E) x α β γ) :
    Shield.Arm (widths E) ((pad R).act x) (lifted α) (lifted β) (lifted γ) :=
  h.imp (ordered R) (ordered R)

theorem all_increase (R : Amount G) (x : Tile G) (α β : Sigma G) :
    total (widths E) x α β ≤ total (widths E) ((pad R).act x) (lifted α) (lifted β) := by
  unfold total
  rw [← inherited _ R x]
  apply compare
  rintro ⟨w,g⟩ _
  cases g with
  | extra => exact Nat.zero_le _
  | @old w g =>
    by_cases h : Shield.Arm (widths E) x α β ⟨w,g⟩
    · exact Nat.le_of_eq ((ite_eq_left h).trans (ite_eq_left (arm_old R h)).symm)
    exact Nat.le_trans (Nat.le_of_eq (ite_eq_right h)) (Nat.zero_le _)

end Padding
end
end WeakUnits.Cells.Plane.Paths.Arms
