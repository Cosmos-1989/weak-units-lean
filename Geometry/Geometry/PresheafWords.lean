module
public import Geometry.PresheafLocalization
public import Geometry.WordComponents

@[expose] public section

/-! # Strict representatives for localized arrows into a local presheaf -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Ordinary (Relative RelFun)
open ObjectProperty (homMk)
open Categories (Base weak localizer)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open WeakUnits.Geometry.Localization (quasi quasiUnit inducedQuasi UnitTransformation ReflectionData)
open Joyal.Image (FullImage Range Essential into incl)

namespace Presented
variable {I : Theta.Cat} {A B T : Full I} {P Q : Presented I}

open WeakUnits.Geometry.Localization (ExactMarks exact_marks saturated_presheaves)
open scoped WeakUnits.Geometry.Sites.Presented

open Categories (Words includeWords)
open WeakUnits.Geometry.Localization (wordComponents HomSpace)
open SSet (π₀ mapπ₀)
variable (P : Presented I)

def word : Full I ⥤ Words P.ambient where
  obj A := ⟨A⟩
  map f := P.ambient.embed.map f
  map_id _ := rfl
  map_comp f g := P.ambient.embed.mul f g

theorem word_inverts : P.tested.IsInvertedBy P.word :=
  fun X Y f h => @Categories.inverts P.ambient ⟨X⟩ ⟨Y⟩ f h

theorem word_descends {f g : A ⟶ B} (h : component f = component g) :
    P.word.map f = P.word.map g :=
  Vertical.descends _ (fun _ _ a e => P.word_inverts a (P.contains_vertical a e)) h

def toHo : Base P.ambient ⥤ Ho I where
  obj X := (project I).obj (P.replacement.obj X.val)
  map f := (project I).map (P.replacement.map f)
  map_id X := (P.replacement ⋙ project I).map_id X.val
  map_comp f g := (P.replacement ⋙ project I).map_comp f g

theorem toHo_inverts : (weak P.ambient).IsInvertedBy P.toHo :=
  fun X Y f w => (invertible _ (P.agrees.fibrant (P.replaced X.val))
    (P.agrees.fibrant (P.replaced Y.val))).mp ((P.detect f).mp w)

theorem equal_words (h : P.models B) (f g : A ⟶ B) :
    P.word.map f = P.word.map g ↔ component f = component g := by
  refine ⟨fun e => ?_,P.word_descends⟩
  have w : IsIso ((project I).map (P.unit.app B)) :=
    (invertible _ (P.agrees.fibrant h) (P.agrees.fibrant (P.replaced B))).mp (P.unit_weak h)
  have c : (project I).map (P.replacement.map f) = (project I).map (P.replacement.map g) :=
    congrArg (Categories.lift P.toHo P.toHo_inverts).map e
  change (project I).map f = (project I).map g
  apply (cancel_mono ((project I).map (P.unit.app B))).mp
  have u (a : A ⟶ B) : (project I).map a ≫ (project I).map (P.unit.app B) =
      (project I).map (P.unit.app A) ≫ (project I).map (P.replacement.map a) :=
    ((project I).map_comp _ _).symm.trans
      ((congrArg (project I).map (P.unit.naturality a)).trans ((project I).map_comp _ _))
  rw [u,u,c]

theorem pull_word (h : P.models T) (a : A ⟶ B) (k : P.tested a) (f : A ⟶ T) :
    ∃ g : B ⟶ T, P.word.map a ≫ P.word.map g = P.word.map f := by
  obtain ⟨p,e⟩ := (pre_bijective a ((P.read_test a).mp k (read T) ((P.agrees.objects _).mp h))).surjective
    ((project I).map f)
  obtain ⟨g,rfl⟩ := (project I).map_surjective p
  exact ⟨g,(P.word.map_comp _ _).symm.trans (P.word_descends e)⟩

end Presented
end
end WeakUnits.Geometry.Sites
