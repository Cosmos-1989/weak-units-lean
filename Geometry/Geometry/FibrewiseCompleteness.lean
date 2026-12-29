module
public import Geometry.SegalStringCriterion
public import WeakUnits.HomsDetermineRows
public import WeakUnits.InvariantFamilies

@[expose] public section

/-! # Testing the complete Segal identity comparison over a constant Kan space -/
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

local instance modelForFibrewiseCompleteness : ModelCategory SSet.{0} := model
open Theta.Positive.Rect.Prolong.Full (axis identityAt)
open Pasting.Degeneracy (inject)
open Pasting.ComponentsOf (saturated)

variable {X : Theta.Pre (Theta.Positive.Rect.delta C)}

theorem identity_comparison (k : Pasting.KanObject (axis X 0))
    (l : Pasting.KanObject (axis X 1)) :
    WeakEquivalence (arrow (inject (identityAt X))) ↔ Pasting.HEquiv (inject (identityAt X)) :=
  (weak_arrow _).trans (Pasting.weakMap_detect ((Pasting.cylinder_iff _).mpr k)
    ((Pasting.cylinder_iff _).mpr (Pasting.ComponentsOf.kan (saturated _) l)))

theorem fibrewise_identity (p : OverConstant.Family X S) (k : Pasting.KanObject S) :
    WeakEquivalence (arrow (inject (identityAt X))) ↔
      ∀ s, WeakEquivalence (arrow (inject (identityAt (p.fibre s)))) :=
  (identity_comparison (X := X) (p.total_kan k _) (p.total_kan k _)).trans
    ((OverConstant.Outer.test_iff p k).trans (forall_congr' fun s =>
      (identity_comparison (X := p.fibre s) (p.fibre_kan s _) (p.fibre_kan s _)).symm))

end Sections
end
end WeakUnits.Geometry.KanQuillen
