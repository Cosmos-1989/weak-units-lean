module
public import Geometry.EnrichedRepresentatives
public import Geometry.NaturalSectionLemma
public import WeakUnits.NaturalWeakMaps

@[expose] public section

/-! # The last arrow of the natural section on the full category of complete models -/
namespace WeakUnits.Geometry.Sites.PrescribedFillers.Tower.Enriched
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Ordinary (RelFun Change)
open Enrichment.Reconstruction (reverse)
open Diagrams.Free.Enriched (reconstruct)
noncomputable section
abbrev returnToModels := reconstruct.follow RecursiveEnrichment.Realization.fibrant

def comparison : Change overTowers returnToModels :=
  ((Enrichment.Reconstruction.source 3).before Sites.choose).after
    (MarkedCompletion.GlobularCylinder.forward 4)

def reassemble : concrete overTowers ⟶ concrete returnToModels where
  app X := (comparison.val X).hom
  naturality _ _ f := congrArg (fun a => a.hom) (comparison.natural f)

theorem reassemble_weak : Comparison reassemble :=
  ⟨spectrum overTowers,spectrum returnToModels,comparison.weak⟩

theorem detects : Tamsamani.DetectsWeak reconstruct :=
  fun f => (Enrichment.Extraction.dk (Sites.choose.map f)).symm.trans (Sites.detects_choose f)

theorem lemma_13_1 :
    Tamsamani.DetectsWeak reconstruct ∧
    Comparison promote ∧ Comparison toMarked ∧ Comparison fromMiddle ∧
    Comparison toSelected ∧ Comparison fromRealised ∧ Comparison link ∧
    Comparison reassemble :=
  by
    obtain ⟨_,a,b,c,d,e,_⟩ := PrescribedFillers.Tower.lemma_13_1
    exact ⟨detects,a,b,c,d,e,⟨spectrum overTowers,spectrum prescribed,link_weak⟩,reassemble_weak⟩

end
end WeakUnits.Geometry.Sites.PrescribedFillers.Tower.Enriched
