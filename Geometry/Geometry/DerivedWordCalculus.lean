module
public import Geometry.DerivedWordEquation

@[expose] public section

/-! # Composition by extension computes composition in the localization -/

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

def wordEquiv (A B : Full I) : π₀ (P.derived A B) ≃ P.ambient.loc.Hom A B :=
  ((raiseComponents _).trans
    (Equiv.ofBijective _ (P.derived_equivalence A B).simplicial)).trans
      (wordComponents (C := P.ambient) A B).symm

theorem derived_word (f : A ⟶ P.replacement.obj B) :
    P.derivedWord A B (component f) = P.ambient.loc.mul (P.ambient.embed.map f)
      (P.ambient.invert (P.unit.app B) (P.unit_tested B)).inv := by
  let u := P.ambient.invert (P.unit.app B) (P.unit_tested B)
  refine Eq.trans ?_ (congrArg (fun t => P.ambient.loc.mul t u.inv)
    (P.derived_word_unit (B := B) f))
  change _ = P.ambient.loc.mul (P.ambient.loc.mul _ u.to) u.inv
  erw [P.ambient.loc.assoc,u.unit,P.ambient.loc.right]

theorem derived_word_arrow (f : A ⟶ B) :
    P.derivedWord A B (component (f ≫ P.unit.app B)) = P.ambient.embed.map f := by
  apply (wordComponents (C := P.ambient) A B).injective
  refine ((wordComponents _ _).apply_symm_apply _).trans ?_
  exact (congrArg (π₀.mk (X := HomSpace (C := P.ambient) A B)) (P.derived_point f)).trans
    (original_component (C := P.ambient) f)

def extendRight (A B : Full I) :
    P.derived A B ⟶ Mapping (P.replacement.obj A) (P.replacement.obj B) :=
  Large.induced (Reflection.extendMap P.theory (read A) (read B))

def derivedCompose (a : π₀ (P.derived A B)) (b : π₀ (P.derived B D)) : π₀ (P.derived A D) :=
  Sites.compose a (mapπ₀ (P.extendRight B D) b)

theorem on_components (f : A ⟶ P.replacement.obj B) (g : B ⟶ P.replacement.obj D) :
    P.derivedCompose (A := A) (B := B) (D := D) (component f) (component g) =
      component (f ≫ P.promote (B := D) g) := by
  refine Eq.trans ?_ (compose_components f (P.promote (B := D) g))
  exact congrArg (Sites.compose (component f)) (congrArg (π₀.mk (X :=
    Mapping (P.replacement.obj B) (P.replacement.obj D))) (P.promote_vertex (B := D) g).symm)

theorem word_product (a : π₀ (P.derived A B)) (b : π₀ (P.derived B D)) :
    P.derivedWord A D (P.derivedCompose (A := A) (B := B) (D := D) a b) =
      P.ambient.loc.mul (P.derivedWord A B a) (P.derivedWord B D b) := by
  obtain ⟨f,rfl⟩ := component_surjective A (P.replacement.obj B) a
  obtain ⟨g,rfl⟩ := component_surjective B (P.replacement.obj D) b
  let p : P.word.obj A ⟶ P.word.obj B := P.derivedWord A B (component f)
  let q : P.word.obj B ⟶ P.word.obj D := P.derivedWord B D (component g)
  let _ := P.word_inverts (P.unit.app D) (P.unit_tested D)
  change _ = p ≫ q
  apply (cancel_mono (P.word.map (P.unit.app D))).mp
  have hf : p ≫ P.word.map (P.unit.app B) = P.word.map f := P.derived_word_unit (B := B) f
  have hg : q ≫ P.word.map (P.unit.app D) = P.word.map g := P.derived_word_unit (B := D) g
  erw [P.on_components (B := B) (D := D),Category.assoc p q,hg]
  have t : P.word.map g = P.word.map (P.unit.app B) ≫ P.word.map (P.promote (B := D) g) :=
    (congrArg P.word.map (P.promote_unit (B := D) g)).symm.trans (P.word.map_comp _ _)
  rw [t,← Category.assoc p,hf,← P.word.map_comp]
  exact P.derived_word_unit (B := D) _

end
end WeakUnits.Geometry.Sites.Presented
