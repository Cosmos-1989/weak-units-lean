module
public import Geometry.EnrichedModelRealization

@[expose] public section

/-! # Strictly enriched representatives in the truncated theta model structure -/
namespace WeakUnits.Geometry.RecursiveEnrichment.Realization
open CategoryTheory HomotopicalAlgebra Categories Cells.Native
open Ordinary (Relative RelFun DiagramInverses)
open Cells.Native.Enrichment (relative)
open Cells.Native.Enrichment.Reconstruction (built reverse)
open WeakUnits.Geometry.Localization (LocalizedComparison Independent)
open WeakUnits.Geometry.Localization.ByCylinders.Model (P Space)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Sites.Presented
open scoped WeakUnits.Geometry.RecursiveEnrichment
noncomputable section
local instance : ModelCategory Space := Sites.Recognition.model P
open Enrichment.Reconstruction (out dk_iso into_out out_into)
open Enrichment.Extraction (enriched)

abbrev intoTheta := Sites.MarkedCompletion.GlobularCylinder.forward 4
abbrev realized (U : Globular.Model 4) : Space := (intoTheta.obj U).obj

def comparisonMap (U : Globular.Model 4) : image (enriched U) ⟶ realized U :=
  (intoTheta.map (a := built (enriched U)) (b := U) (out U)).hom

theorem comparison_weak (U : Globular.Model 4) : Sites.pointwise _ (comparisonMap U) :=
  intoTheta.weak (a := built (enriched U)) (b := U) (out U)
    (dk_iso _ _ (out_into U) (into_out U))

theorem theorem_1_1 (A : Space) (h : IsFibrant A) :
    ∃ U : Enrichment.Category 3, ∃ f : image U ⟶ A,
      WeakEquivalence f ∧ ∃ g : A ⟶ image U, WeakEquivalence g ∧ Sites.Inverse f g := by
  obtain ⟨c,t⟩ := (Localization.ByCylinders.Model.objects A).mp h
  obtain ⟨U,f,w,_⟩ := Sites.MarkedCompletion.GlobularCylinder.theorem_1_1 A c t
  let g := comparisonMap U ≫ f
  have e : Sites.pointwise _ g := fun y => (Small.weak_iff _).mpr
    (Pasting.KanTest.comp ((Small.weak_iff _).mp (comparison_weak U y))
      ((Small.weak_iff _).mp (w y)))
  have a := values (enriched U)
  obtain ⟨l,v,m⟩ := Sites.inverse ((Localization.ByCylinders.Model.objects _).mp a).1.1 c.1 g e
  exact ⟨enriched U,g,(Sites.Recognition.on_fibrants P g a h).mpr e,l,
    (Sites.Recognition.on_fibrants P l h a).mpr v,m⟩

theorem arbitrary (A : Space) :
    ∃ U : Enrichment.Category 3, ∃ f : A ⟶ image U, WeakEquivalence f := by
  obtain ⟨k,_,l⟩ := Sites.Recognition.replacement P A
  obtain ⟨U,_,_,g,w,_⟩ := theorem_1_1 _ k
  exact ⟨U,P.unit.app A ≫ g,by infer_instance⟩

end
end WeakUnits.Geometry.RecursiveEnrichment.Realization
