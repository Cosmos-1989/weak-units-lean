module
public import Geometry.EnrichedSectionArrows

@[expose] public section

/-! # Seven natural weak comparison arrows through marked models on the original target category -/
namespace WeakUnits.Geometry.Sites.PrescribedFillers.Tower.Enriched
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Ordinary (RelFun Change)
open Enrichment.Reconstruction (reverse)
open Diagrams.Free.Enriched (reconstruct)
open RecursiveEnrichment.Realization (fibrant)
noncomputable section
open Rewriting.Construction.Tower.Replacement (markedReplacement bridge)
open Ordinary (Zigzag)
open ObjectProperty (homMk)

def lift {F G : Endo} (v : concrete F ⟶ concrete G) (w : Comparison v) : Change F G where
  val X := homMk (v.app X)
  weak := w.point
  natural f := ObjectProperty.hom_ext _ (v.naturality f)

abbrev initial : Endo := RelFun.identity (thetaModels 4)
abbrev R₁ := written Rewriting.Construction.Tower.Replacement.replacement
abbrev R₂ := written markedReplacement
abbrev R₃ := written bridge
abbrev R₄ := written Rewriting.Construction.Tower.Replacement.realization

theorem section_zigzag : Zigzag initial returnToModels := by
  obtain ⟨_,a,b,c,d,e,p,q⟩ := lemma_13_1
  have m₁ : Change initial R₁ := lift (F := initial) (G := R₁) promote a
  have m₂ : Change R₁ R₂ := lift (F := R₁) (G := R₂) toMarked b
  have m₃ : Change R₃ R₂ := lift (F := R₃) (G := R₂) fromMiddle c
  have m₄ : Change R₃ R₄ := lift (F := R₃) (G := R₄) toSelected d
  have m₅ : Change prescribed R₄ := lift (F := prescribed) (G := R₄) fromRealised e
  have m₆ : Change overTowers prescribed := lift (F := overTowers) (G := prescribed) link p
  have m₇ : Change overTowers returnToModels :=
    lift (F := overTowers) (G := returnToModels) reassemble q
  exact .join (.step m₁) (.join (.step m₂) (.join (.rev (.step m₃))
    (.join (.step m₄) (.join (.rev (.step m₅)) (.join (.rev (.step m₆)) (.step m₇))))))

end
end WeakUnits.Geometry.Sites.PrescribedFillers.Tower.Enriched
