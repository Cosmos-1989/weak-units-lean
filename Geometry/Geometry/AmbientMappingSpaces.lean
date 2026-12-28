module
public import Geometry.AmbientMappingExtension

@[expose] public section

/-! # Simplicial mapping spaces for the localization of the entire presheaf category -/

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

def derivedMap (A B : Full I) : Tamsamani.Hom (P.derivedSpace A B) (P.ambientSpace A B) :=
  (P.derived_comparison A B).choose

theorem derived_invertible (A B : Full I) : Invertible (P.derivedMap A B) :=
  (P.derived_comparison A B).choose_spec.1

def derivedToHomSpace (A B : Full I) :
    Large.upSet (P.derived A B) ⟶ HomSpace (C := P.ambient) A B :=
  Large.induced ((leave _).comp (P.derivedMap A B))

theorem derived_equivalence (A B : Full I) : Detected (P.derivedToHomSpace A B) := by
  have l : Invertible (leave (P.derivedSpace A B)) := ⟨enter _,.refl _,.refl _⟩
  exact Bisimplicial.SegalFibre.detect (l.comp (P.derived_invertible A B))

theorem derived_point (f : A ⟶ B) :
    (P.derivedToHomSpace A B).app (op ⦋0⦌)
      (ULift.up (vertices A (P.replacement.obj B) (f ≫ P.unit.app B))) =
        originalVertex (C := P.ambient) f :=
  app_eq (n := 0) (p := ()) (k := 0) (P.derived_comparison A B).choose_spec.2.1 f

def extendToReplacements (A B : Full I) :
    Large.upSet (P.derived A B) ⟶ Large.upSet (Mapping (P.replacement.obj A) (P.replacement.obj B)) :=
  Large.induced (((leave _).comp (Reflection.extendMap P.theory (read A) (read B))).comp (enter _))

theorem derived_triangle (A B : Full I) :
    Nonempty (SSet.Homotopy (P.derivedToHomSpace A B ≫ onHom P.toModels A B)
      (P.extendToReplacements A B ≫ P.mapToHomSpace (P.toModels.obj A) (P.toModels.obj B))) :=
  simplicial_homotopy ((P.derived_comparison A B).choose_spec.2.2.pre (leave _))
    (MG.maps_kan (Sites.identities _) _ _)

theorem extend_equivalence (A B : Full I) : Detected (P.extendToReplacements A B) := by
  have l : Invertible (leave (P.derivedSpace A B)) := ⟨enter _,.refl _,.refl _⟩
  have r : Invertible (enter (P.raw (P.toModels.obj A) (P.toModels.obj B))) :=
    ⟨leave _,.refl _,.refl _⟩
  exact Bisimplicial.SegalFibre.detect
    ((l.comp (Reflection.extend_equiv P.theory (read A) (read B))).comp r)

end
end WeakUnits.Geometry.Sites.Presented
