module
public import Geometry.CompletedEnrichedTruncation
public import Geometry.RecursiveCylinder
public import WeakUnits.SuccessiveTruncationDK

@[expose] public section

/-! # Mathlib essential surjectivity and maps of the actual successive realizations of the homs -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Enriched.Successive
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells.Native
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Realized (Chosen Assigned ByLabels entry preferred preferred_labels recursiveTargets)
open Cells.Native.Enrichment.SuccessiveActions (truncation onCategory changeFunctor)
noncomputable section
variable {n : ℕ} {P : Chosen n} {M : Assigned P} (h : ByLabels M)
    {A B : Enrichment.Category n} (F : Enrichment.Functor A B)
abbrev OrdinaryModel (A : Enrichment.Category n) := Categories.Object (truncation h A)

def induced : OrdinaryModel h A ⥤ OrdinaryModel h B := Categories.functor (onCategory h F)

def comparison (A : Enrichment.Category n) : Truncation A ⥤ OrdinaryModel h A :=
  Categories.functor (changeFunctor h A)

theorem equivalence (A : Enrichment.Category n) : (comparison h A).IsEquivalence :=
  Categories.equivalence (Enrichment.SuccessiveActions.equivalence h A)

abbrev maps (M : Assigned P) (F : Enrichment.Functor A B) (x y : A.O) :=
  transform (entry M (F.arr x y))

theorem definition_7_1 : F.DK ↔ (induced h F).EssSurj ∧
    ∀ x y, pointwise (theta n) (maps M F x y) := by
  rw [Enrichment.SuccessiveActions.definition_7_1 h F]
  exact and_congr (WeakUnits.Geometry.Units.Local.ess_surj_iff (onCategory h F)).symm
    (forall_congr' fun x => forall_congr' fun y =>
      (pointwise_fibrant (maps M F x y)
        (GlobularCylinder.Recursive.target (P (A.hom x y))).1.1
        (GlobularCylinder.Recursive.target (P (B.hom (F.obj x) (F.obj y)))).1.1).symm)

theorem detects : pointwise (theta (n+1)) (realize F) ↔
    (induced h F).IsEquivalence ∧ ∀ x y, pointwise (theta n) (maps M F x y) := by
  rw [criterion]
  exact ⟨fun e => ⟨Categories.equivalence
    ((Enrichment.SuccessiveActions.detects h F).mp e).1,((definition_7_1 h F).mp e).2⟩,
    fun e => (definition_7_1 h F).mpr ⟨e.1.essSurj,e.2⟩⟩

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Enriched.Successive
