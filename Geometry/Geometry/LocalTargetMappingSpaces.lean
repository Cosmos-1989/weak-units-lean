module
public import Geometry.AmbientMappingSpaces

@[expose] public section

/-! # No source replacement is needed for mapping into a local target -/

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

def rawToAmbient (A B : Full I) :
    Large.upSet (Mapping A B) ⟶ HomSpace (C := P.ambient) A B :=
  Large.induced (((leave _).comp (Reflection.post P.theory (read A) (read B))).comp
    (P.derivedMap A B))

theorem raw_point (f : A ⟶ B) :
    (P.rawToAmbient A B).app (op ⦋0⦌) (ULift.up (vertices A B f)) =
      originalVertex (C := P.ambient) f :=
  P.derived_point f

theorem raw_equivalence (A : Full I) (k : P.models B) :
    Detected (P.rawToAmbient A B) := by
  have l : Invertible (leave (Reflection.maps (read A) (read B))) :=
    ⟨enter _,.refl _,.refl _⟩
  exact Bisimplicial.SegalFibre.detect ((l.comp (Reflection.post_equiv P.theory
    (read A) ((P.agrees.objects _).mp k))).comp (P.derived_invertible A B))

theorem raw_components (A : Full I) (k : P.models B) (c : π₀ (Mapping A B)) :
    mapπ₀ (P.rawToAmbient A B) (raiseComponents _ c) = P.ambientComponents A k c := by
  obtain ⟨f,rfl⟩ := component_surjective A B c
  refine Eq.trans ?_ (congrArg (wordComponents (C := P.ambient) A B)
    (P.componentsToWords_map k f)).symm
  refine Eq.trans ?_ (original_component (C := P.ambient) f)
  exact congrArg (π₀.mk (X := HomSpace (C := P.ambient) A B)) (P.raw_point f)

theorem raw_compatibility (A B : Full I) :
    Nonempty (SSet.Homotopy (P.rawToAmbient A B ≫ onHom P.toModels A B)
      (Large.induced (((leave _).comp (Reflection.map P.theory (read A) (read B))).comp (enter _))
        ≫ P.mapToHomSpace (P.toModels.obj A) (P.toModels.obj B))) := by
  have h := (P.derived_comparison A B).choose_spec.2.2.pre (Reflection.post P.theory (read A) (read B))
  have e : (Reflection.post P.theory (read A) (read B)).comp (P.extended A B) =
      (Reflection.map P.theory (read A) (read B)).comp
        (P.originalMap (P.toModels.obj A) (P.toModels.obj B)) :=
    congrArg (fun z => Tamsamani.Hom.comp z (P.originalMap (P.toModels.obj A) (P.toModels.obj B)))
      (Reflection.on_original P.theory (read A) (read B))
  rw [e] at h
  exact simplicial_homotopy (h.pre (leave _)) (MG.maps_kan (Sites.identities _) _ _)

end
end WeakUnits.Geometry.Sites.Presented
