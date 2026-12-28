module
public import WeakUnits.WalkingProjection

@[expose] public section

/-! # Both selector tests with exactly the directions of the given globular object -/

namespace WeakUnits.Cells.Native.J
open Tower (Strict)
open Tower.Coord
noncomputable section
variable {m n : Nat}

open Tower.Tensor
variable (X : Globular (m+1))

def Inner : Prop :=
  Functorial X.tail ∧
    ∀ x y z : X.layer.X (), Tower.Tensor.Preserves (comp X.bound X.tail x y z)

theorem composition (r : Inner X) : Binary X.bound X.tail () :=
  (composition_iff r.1).mpr r.2

theorem inner (r : Functorial X) : Inner X := by
  have k := (definition_7_1 (U := X.tail) (h := X.bound)).mp
    (by rw [Tower.rebuild]; exact r)
  exact ⟨k.1,k.2.1 ()⟩

theorem fits_hom (m : Nat) : 0 + 1 + m ≤ m + 1 := by omega

variable {x : X.layer.X ()} (q : Cells.Hom X.tail.layer x x)

abbrev ChoiceAt := Choice (fits_hom m) X.tail q

def Translates (t : ChoiceAt X q) : Prop :=
  equivalent X.tail (bd x x) (X.tail.layer.op (high X.bound x x x) q q) q ∧
    (∀ y : X.layer.X (), ((leftPair (h := X.bound) t y).seq (comp X.bound X.tail x x y)).DK) ∧
    (∀ y : X.layer.X (), ((rightPair (h := X.bound) t y).seq (comp X.bound X.tail y x x)).DK)

theorem point_in_hom (b : m+1 ≤ 4) (r : Inner X) : Nonempty (ChoiceAt X q) :=
  lemma_14_1_cells _ (by omega) ((functorial_iff _).mp r.1) q

/-- Proposition 14.2 for the native globular object. The two hypotheses
in Inner do not assert the existence of any outer unit. -/
theorem proposition_14_2_model (b : m+1 ≤ 4) (r : Inner X) :
    (WeakUnit (composition X r) q ↔ ∃ t : ChoiceAt X q, Translates X q t) ∧
    (WeakUnit (composition X r) q ↔ ∀ t : ChoiceAt X q, Translates X q t) := by
  letI : UpToFour (m+1) := ⟨b⟩
  exact proposition_14_2_functors r.1 (composition X r) q (fits_hom m)

theorem any_choice (r : Inner X) (t : ChoiceAt X q) :
    WeakUnit (composition X r) q ↔ Translates X q t :=
  strict_test r.1 (composition X r) t

end
end WeakUnits.Cells.Native.J
