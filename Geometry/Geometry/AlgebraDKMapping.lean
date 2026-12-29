module
public import Geometry.GridDKCriterion
public import WeakUnits.AlgebraDKLocalization
public import WeakUnits.KanMappingSpaces

@[expose] public section

/-! # The intrinsic Dwyer–Kan criterion for algebras in the simplicial model -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Sections
open Theta.Bisimplex.Total
variable {A B E S K L : Pasting.Simp}
open Theta.Positive.Rect.Algebra
open Theta.Bisimplex.Total.Families
variable {C : Theta.Cat}

local instance modelForAlgebraDKMapping : ModelCategory SSet.{0} := model
open Theta.Positive.Rect (product)
open Theta.Positive.Rect.Multi (Fold)
open DwyerKan (algebraic assemble completion)
open Theta.Positive.Rect.Algebra.Diagram (DK)

theorem test_kan {f : Pasting.Map A B} (a : Pasting.KanObject A) (b : Pasting.KanObject B) :
    WeakEquivalence (arrow f) ↔ Pasting.HEquiv f :=
  (weak_arrow _).trans (Pasting.weakMap_detect
    ((Pasting.cylinder_iff _).mpr a) ((Pasting.cylinder_iff _).mpr b))

variable {n : ℕ} {X Y : (algebraic n).Obj}

theorem algebra_mapping (f : (algebraic n).Hom X Y) :
    DK f ↔ ∀ (T : Theta.Pre (product (n+1))), Fold (n+1) T →
      WeakEquivalence (arrow (Theta.Transform.into ((assemble n).map f) T)) := by
  rw [DwyerKan.mapping_test f]
  exact forall_congr' fun T => forall_congr' fun k =>
    (test_kan (Theta.Positive.Entire.mapping_kan _ k.injective)
      (Theta.Positive.Entire.mapping_kan _ k.injective)).symm

theorem algebra_completion (f : (algebraic n).Hom X Y) :
    DK f ↔
      WeakEquivalence (arrow ((completion n).map f).base) ∧
      ∀ i, WeakEquivalence (arrow (((completion n).map f).val.val i)) := by
  have w := DwyerKan.completion_dk f
  let M := ((completion n).obj X).val.val
  let N := ((completion n).obj Y).val.val
  exact w.trans (and_congr (test_kan M.parameter.kan N.parameter.kan).symm
    (forall_congr' fun i => (test_kan (M.good.kan i) (N.good.kan _)).symm))

end Sections
end
end WeakUnits.Geometry.KanQuillen
