module
public import Geometry.EnrichedLocalizations
public import Geometry.ModelLocalization

@[expose] public section

/-! # Realization on the recursively specified relative category of strict four-dimensional enrichments -/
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
abbrev fibrant := (reverse 3).follow (Sites.MarkedCompletion.GlobularCylinder.forward 4)
abbrev forward := fibrant.follow P.forget
abbrev backward := P.toModels.follow (Sites.choose.follow (Enrichment.Extraction.functor 3))

abbrev image (A : Enrichment.Category 3) : Space := forward.obj A

abbrev imageMap {A B : Enrichment.Category 3} (p : Enrichment.Functor A B) :
    image A ⟶ image B := forward.map p

theorem values (A : Enrichment.Category 3) : IsFibrant (image A) :=
  (Localization.ByCylinders.Model.objects _).mpr (fibrant.obj A).property

theorem detects {A B : Enrichment.Category 3} (p : Enrichment.Functor A B) :
    WeakEquivalence (imageMap p) ↔ p.DK :=
  (Sites.Recognition.on_fibrants P _ (values A) (values B)).trans
    ((Sites.MarkedCompletion.GlobularCylinder.detects 4 (reverse 3 |>.map p)).trans
      (Enrichment.Reconstruction.detects p))

theorem diagrams : DiagramInverses forward backward :=
  (((Enrichment.Reconstruction.global 3).swap.diagrams.comp
    Sites.MarkedCompletion.GlobularCylinder.diagrams).comp P.backward)

theorem comparison : Localization.Comparison forward backward :=
  Localization.compared (Strings.both (diagrams.localize_both
    (Enrichment.Reconstruction.laws 3) P.weak_laws
    (Enrichment.Reconstruction.identities 3) P.ids))

theorem theorem_1_2 :
    LocalizedComparison forward backward ∧ Independent forward backward ∧
      Categories.Pair forward backward :=
  ⟨comparison.localizedComparison,comparison.in_models,comparison.diagrams.localized.ordinary⟩

end
end WeakUnits.Geometry.RecursiveEnrichment.Realization
