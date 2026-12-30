module
public import Geometry.CompletedEnrichedTheorem
public import Geometry.RealizedOrdinaryTest
public import WeakUnits.EnrichedTruncationDK

@[expose] public section

/-! # Essential surjectivity in the ordinary category and the equivalences of completed homs -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Enrichment.Reconstruction (built onFunctor Comparison)
open GlobularCylinder (weakUnits marked)
noncomputable section
variable {n : ℕ} {A B : Enrichment.Category n}
open Enrichment.Actions (onCategory truncation)
open Categories (Object)
variable (F : Enrichment.Functor A B)
abbrev Truncation (C : Enrichment.Category n) := Object (truncation C)

def induced : Truncation A ⥤ Truncation B := Categories.functor (onCategory F)

theorem definition_7_1 : F.DK ↔ (induced F).EssSurj ∧
    ∀ x y, pointwise (theta n) (lowerMap F x y) := by
  rw [Enrichment.Actions.definition_7_1]
  exact and_congr (WeakUnits.Geometry.Units.Local.ess_surj_iff (onCategory F)).symm
    (forall_congr' fun x => forall_congr' fun y => (detects (marked (F.arr x y))).symm)

theorem ordinary_equivalence (e : F.DK) : (induced F).IsEquivalence :=
  Categories.equivalence (Enrichment.Actions.equivalence F e)

theorem by_fibres : pointwise (theta (n+1)) (realize F) ↔ (induced F).EssSurj ∧
    ∀ x y, Realization.Pointwise (fibreMap F x y) :=
  (criterion F).trans ((definition_7_1 F).trans (and_congr Iff.rfl
    (forall_congr' fun x => forall_congr' fun y => (hom_criterion F x y).symm)))

theorem reflects : pointwise (theta (n+1)) (realize F) ↔ (induced F).IsEquivalence ∧
    ∀ x y, pointwise (theta n) (lowerMap F x y) := by
  rw [criterion]
  exact ⟨fun e => ⟨ordinary_equivalence F e,((definition_7_1 F).mp e).2⟩,
    fun e => (definition_7_1 F).mpr ⟨e.1.essSurj,e.2⟩⟩

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
