module
public import Geometry.ReflectedWords

@[expose] public section

/-! # Every derived vertex represents its own arrow followed by the inverse unit -/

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

def promote (f : A ⟶ P.replacement.obj B) : P.replacement.obj A ⟶ P.replacement.obj B :=
  (vertices _ _).symm ((P.extendToReplacements A B).app (op ⦋0⦌)
    (ULift.up (vertices _ _ f))).down

theorem promote_vertex (f : A ⟶ P.replacement.obj B) :
    vertices _ _ (P.promote (B := B) f) =
      ((P.extendToReplacements A B).app (op ⦋0⦌) (ULift.up (vertices _ _ f))).down :=
  (vertices _ _).apply_symm_apply _

theorem promote_unit (f : A ⟶ P.replacement.obj B) :
    P.unit.app A ≫ P.promote (B := B) f = f := by
  apply (vertices _ _).injective
  refine (congrArg ((Sites.pre (P.unit.app A) (P.replacement.obj B)).app (op ⦋0⦌))
    (P.promote_vertex (B := B) f)).trans ?_
  exact app_eq (n := 0) (p := ()) (k := 0)
    (Reflection.restrict_extend P.theory (read A) (read B)) (vertices _ _ f)

def derivedWord (A B : Full I) (c : π₀ (P.derived A B)) : P.ambient.loc.Hom A B :=
  (wordComponents (C := P.ambient) A B).symm (mapπ₀ (P.derivedToHomSpace A B) (raiseComponents _ c))

theorem derived_word_map (f : A ⟶ P.replacement.obj B) :
    P.toModels.induced.map (P.derivedWord A B (component f)) =
      (Sites.models P.models).embed.map (P.embedMap (A := A) (B := B) (P.promote (B := B) f)) := by
  let w := P.derivedWord A B (component f)
  let v := P.embedMap (A := A) (B := B) (P.promote (B := B) f)
  have t : wordComponents (C := P.ambient) A B w =
      mapπ₀ (P.derivedToHomSpace A B) (raiseComponents _ (component f)) :=
    (wordComponents _ _).apply_symm_apply _
  apply (wordComponents (C := Sites.models P.models) (P.newObject A) (P.newObject B)).injective
  refine (WeakUnits.Geometry.Localization.wordComponents_map P.toModels A B w).symm.trans ?_
  rw [t]
  have q : Large.Path (P.derivedToHomSpace A B ≫ onHom P.toModels A B)
      (P.extendToReplacements A B ≫ P.mapToHomSpace (P.newObject A) (P.newObject B)) :=
    .rel _ _ (P.derived_triangle A B)
  refine (q.components (raiseComponents _ (component f))).trans ?_
  refine Eq.trans ?_ (original_component (C := Sites.models P.models) v)
  have r := P.original_point (X := P.newObject A) (Y := P.newObject B) v
  have a := congrArg (fun z =>
    (P.mapToHomSpace (P.newObject A) (P.newObject B)).app (op ⦋0⦌) (ULift.up z))
    (P.promote_vertex (B := B) f)
  exact congrArg (π₀.mk (X := HomSpace (C := Sites.models P.models) (P.newObject A) (P.newObject B)))
    (a.symm.trans r)

theorem derived_word_unit (f : A ⟶ P.replacement.obj B) :
    P.ambient.loc.mul (P.derivedWord A B (component f)) (P.ambient.embed.map (P.unit.app B)) =
      P.ambient.embed.map f :=
  (P.word_equation _ _ (P.derived_word_map (B := B) f)).trans
    (congrArg P.ambient.embed.map (P.promote_unit (B := B) f))

end
end WeakUnits.Geometry.Sites.Presented
