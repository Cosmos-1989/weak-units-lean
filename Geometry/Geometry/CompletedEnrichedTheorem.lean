module
public import Geometry.CompletedEnrichedFunctor
public import Geometry.CompletedEnrichedNaturality

@[expose] public section

/-! # Proposition 7.4 for strict enrichments with marked weak units in all dimensions -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Enrichment.Reconstruction (built onFunctor Comparison)
open GlobularCylinder (weakUnits marked)
noncomputable section
variable {n : ℕ} {A B : Enrichment.Category n}
open RecognitionTest (ExactCells)

theorem proposition_7_4 (A : Enrichment.Category n) :
    spaces (n+1) (target A) ∧
    Result (weakUnits (built A)) ∧
    (∀ T : Pre (theta (n+1)), Outer.CompleteSegal T →
      MarkedSpace.Comparison (weakUnits (built A)) T) ∧
    ExactCells (built A).val (CellLabels.names (built A).val) ∧
    Outer.DK.Dense (C := theta n) (X := read (target A)) (name A) ∧
    (∀ x y : A.O, Realization.Pointwise (homComparison A x y)) ∧
    ∀ {B : Enrichment.Category n} (F : Enrichment.Functor A B),
      (label (weakUnits (built A))).seq (Positive.arrow (site (n+1)) (readMap (realize F))) =
      ((onFunctor F).read.onNerve.mor .unit).seq (label (weakUnits (built B))) ∧
      (pointwise (theta (n+1)) (realize F) ↔ F.DK) ∧
      ∀ x y : A.O, (Realization.Pointwise (fibreMap F x y) ↔ pointwise (theta n) (lowerMap F x y)) ∧
        ∀ t : (theta n).Obj, Pasting.Homotopic
          (((homComparison A x y).val t).thenMap ((fibreMap F x y).val t))
          (((readMap (lowerMap F x y)).val t).thenMap ((homComparison B (F.obj x) (F.obj y)).val t)) :=
  ⟨GlobularCylinder.target (built A),result _,fun _ k => MarkedSpace.comparison _ _ k,
    CellLabels.exact (built A).val (built A).property,dense A,hom_equivalence A,
    fun F => ⟨labels F,criterion F,fun x y => ⟨hom_criterion F x y,hom_natural F x y⟩⟩⟩

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
