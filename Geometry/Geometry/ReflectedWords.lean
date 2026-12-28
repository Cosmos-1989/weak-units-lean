module
public import Geometry.LocalTargetMappingSpaces

@[expose] public section

/-! # Identification of localized words by their images under replacement -/

namespace WeakUnits.Geometry.Sites.Presented
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Rezk.Kan
open WeakUnits.Geometry.Localization (HomSpace)
open WeakUnits.Geometry.Localization.Enrichment (presents)
open WeakUnits.Geometry.Bisimplicial.SegalFibre (Detected)
open scoped WeakUnits.Geometry.Sites
open TupleFrame (enter leave)
variable {I : Theta.Cat} (P : Presented I) {A B D L : Full I}

open scoped WeakUnits.Geometry.Sites.Presented
open SSet (π₀ mapπ₀)
open WeakUnits.Geometry.Localization (originalVertex original_component wordComponents onHom)
open Large (raiseComponents)
open Rezk.Kan.Enriched

abbrev newObject (A : Full I) := P.toModels.obj A

def embedMap (v : P.replacement.obj A ⟶ P.replacement.obj B) :
    (Sites.models P.models).Hom (P.newObject A) (P.newObject B) :=
  ObjectProperty.homMk v

theorem unit_coherent (A : Full I) :
    P.toModels.induced.map (P.ambient.embed.map (P.unit.app A)) =
      (Sites.models P.models).embed.map
        (P.embedMap (A := A) (B := P.replacement.obj A) (P.unit.app (P.replacement.obj A))) := by
  refine (P.modelWords_map (P.toModels.map (P.unit.app A))).symm.trans ?_
  exact (congrArg (P.modelWords (P.newObject A) (P.newObject (P.replacement.obj A)))
    (P.coherent A)).trans (P.modelWords_map _)

theorem word_equation (w : P.ambient.loc.Hom A B)
    (v : P.replacement.obj A ⟶ P.replacement.obj B)
    (h : P.toModels.induced.map w = (Sites.models P.models).embed.map
      (P.embedMap (A := A) (B := B) v)) :
    P.ambient.loc.mul w (P.ambient.embed.map (P.unit.app B)) =
      P.ambient.embed.map (P.unit.app A ≫ v) := by
  apply (P.comparison.diagrams.localized.higher.ordinary.1 A (P.replacement.obj B)).1
  have t : P.ambient.embed.map (P.unit.app A ≫ v) =
      P.ambient.loc.mul (P.ambient.embed.map (P.unit.app A)) (P.ambient.embed.map v) :=
    P.ambient.embed.mul _ _
  erw [t,P.toModels.induced.mul,P.toModels.induced.mul,h]
  erw [P.unit_coherent B,P.unit_coherent A,P.toModels.map_embed v,
    ← (Sites.models P.models).embed.mul,← (Sites.models P.models).embed.mul]
  apply congrArg (Sites.models P.models).embed.map
  exact ObjectProperty.hom_ext _ (P.unit.naturality v)

end
end WeakUnits.Geometry.Sites.Presented
