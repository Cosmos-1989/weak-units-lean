module
public import WeakUnits.LetterFactors

@[expose] public section

/-! # Old letters in the padded term occur with exactly their original multiplicities -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ribbon
open PathCode
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {u v w : Piece (paths E)} {x y z : Tile K} {i j m n : Nat}

open Paths Panel
namespace Adjoin
variable (R : Amount G) {a b : Sigma G}

def lifted (a : Sigma G) : Sigma (Adjoin G) := ⟨_,old a.2⟩

theorem count_old (a b : Sigma G) : (mark (lifted a)).onGen (old b.2) = (mark a).onGen b.2 := by
  change (mark (lifted a)).onGen (lifted b).2 = _
  rw [mark_single (lifted a) (lifted b),mark_single]
  have t : lifted b = lifted a ↔ b = a := by
    cases a
    cases b
    constructor
    · intro h
      obtain ⟨rfl,e⟩ := Sigma.mk.inj h
      cases eq_of_heq e
      rfl
    exact fun e => congrArg lifted e
  by_cases h : b = a
  · rw [ite_eq_left (t.mpr h),ite_eq_left h]
  rw [ite_eq_right (mt t.mp h),ite_eq_right h]

theorem count_extra (a b : Sigma G) (d : Bool) (n j : Nat) (t : Sigma E) :
    (mark (lifted a)).onGen (extra b d n j t) = 0 := by
  rw [mark_single _ ⟨_,extra b d n j t⟩]
  apply ite_eq_right
  intro h
  cases a
  unfold lifted at h
  cases h

theorem row_empty (a : Sigma G) {d : Bool} {x : Tile (Adjoin G)}
    (p : Row (ink b d n) i u x) : (mark (lifted a)).count x = 0 := by
  induction p with
  | single => exact count_extra _ _ _ _ _ _
  | cons _ _ _ k ih =>
    rw [Weight.add _ k,ih,Nat.add_zero]
    exact count_extra _ _ _ _ _ _

theorem sheet_empty (a : Sigma G) {d : Bool} {x : Tile (Adjoin G)}
    (p : Sheet (ink b d) i u j n x) : (mark (lifted a)).count x = 0 := by
  induction p with
  | one h => exact row_empty a h
  | snoc _ h k ih => rw [Weight.add _ k,ih,row_empty a h]

theorem count_one (a : Sigma G) {w} (g : G w) :
    (mark (lifted a)).count ((pad R).act (Tile.symbol g)) = (mark a).onGen g := by
  obtain ⟨x,h,k⟩ := made R g
  have t : (mark (lifted a)).count x = (mark a).onGen g := by
    generalize R.inlet ⟨w,g⟩ = o at h
    cases h with
    | zero => exact count_old a ⟨_,g⟩
    | add p r =>
      rw [Weight.add _ r,sheet_empty a p,Nat.zero_add]
      exact count_old a ⟨_,g⟩
  generalize (pad R).act (Tile.symbol g) = y at k ⊢
  generalize R.outlet ⟨w,g⟩ = o at k
  cases k with
  | zero => exact t
  | add p r => rw [Weight.add _ r,sheet_empty a p,Nat.add_zero,t]

theorem multiplicity (a : Sigma G) (x : Tile G) :
    (mark (lifted a)).count ((pad R).act x) = (mark a).count x :=
  (pad R).weight_image _ _ (count_one R a) x

end Adjoin

end Ribbon

end
end WeakUnits.Cells.Plane
