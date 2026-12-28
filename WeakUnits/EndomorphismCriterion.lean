module
public import WeakUnits.SingleTranslation

@[expose] public section

variable {width : Nat}

/-! # Two reductions of the strict test to endomorphisms -/

namespace WeakUnits.Cells.Native.J
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down)
open Labels.Arrays
open Labels.Arrays.PointModel (indiscrete level vertex selectObj)
noncomputable section
variable {B C : Type} {d m n : Nat} {S : Signature B d width} {T : Signature C d width}
    {A : Layer S} {a : B}

open Labels.Arrays.PointModel
open Tower (Strict)
open Tower.Coord

variable {U : Tower width A.next n} {h : d < width} {x : A.X a} {e : d+1+n ≤ width}
    {q : U.layer.X (bd x x)}

open Tower.Tensor

open Tower.Tensor (Binary Functorial functorial_iff)

/-- Once a passing choice exists at x, only one endomorphism test is needed. -/
theorem one_sided [UpToFour width] (r : Cellular U) (g : ClosedAt h U a)
    {p : Cells.Hom U.layer x x} (s : Choice e U p) (v : passes h s)
    (q : Cells.Hom U.layer x x) (t : Choice e U q) :
    (passes h t ↔ equivalent U (bd x x) (U.layer.op (high h x x x) q q) q ∧
      leftDK t.map (b := ()) (high h x x x)) ∧
    (passes h t ↔ equivalent U (bd x x) (U.layer.op (high h x x x) q q) q ∧
      rightDK t.map (b := ()) (high h x x x)) := by
  have R := (cellular_iff U).mp r
  have c := (closedAt_iff a R).mpr g
  have D := realized R c
  have b (z : Cells.Hom U.layer x x) (i : Choice e U z) :
      WeakUnit D z ↔ passes h i := (unit_test R c D z).trans (test_choice c R i)
  have u := (b p s).mpr v
  refine ⟨(b q t).symm.trans ((left_only R D t u).trans (and_congr Iff.rfl ?_)),
    (b q t).symm.trans ((right_only R D t u).trans (and_congr Iff.rfl ?_))⟩
  · rw [left_factor]
    exact (Strict.dk_cells R _).trans (left_translation h t x)
  rw [right_factor]
  exact (Strict.dk_cells R _).trans (right_translation h t x)

end
end WeakUnits.Cells.Native.J
