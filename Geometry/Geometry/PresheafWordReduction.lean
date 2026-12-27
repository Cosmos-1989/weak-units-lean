module
public import Geometry.PresheafWords

@[expose] public section

/-! # Reducing a zigzag into a local presheaf to a single natural transformation -/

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

def represented {A B : Full I} (w : P.ambient.Word A B) :
    P.word.obj A ⟶ P.word.obj B :=
  Quotient.mk (P.ambient.equations _ _) w

abbrev asDiagram (A : P.ambient.Obj) : Full I := A

theorem reduce_word (h : P.models T) {A B : P.ambient.Obj} (w : P.ambient.Word A B)
    (f : P.asDiagram B ⟶ T) : ∃ g : P.asDiagram A ⟶ T, P.represented w ≫ P.word.map f = P.word.map g := by
  induction w with
  | @arrow X Y a => exact ⟨(show P.asDiagram X ⟶ P.asDiagram Y from a) ≫ f,(P.word.map_comp a f).symm⟩
  | @undo X Y a k =>
    obtain ⟨g,q⟩ := P.pull_word h a k f
    refine ⟨g,?_⟩
    rw [← q,← Category.assoc]
    have e : P.represented (.undo a k) ≫ P.word.map a = 𝟙 (P.word.obj Y) :=
      (P.ambient.invert a k).counit
    rw [e,Category.id_comp]
  | join p q l r =>
    obtain ⟨b,hb⟩ := r f
    obtain ⟨a,ha⟩ := l b
    refine ⟨a,?_⟩
    change (P.represented p ≫ P.represented q) ≫ P.word.map f = _
    rw [Category.assoc,hb,ha]

theorem reduce (A : Full I) (h : P.models B) :
    Function.Surjective (P.word.map (X := A) (Y := B)) := by
  intro w
  obtain ⟨v,rfl⟩ := Quotient.exists_rep (s := P.ambient.equations A B) w
  obtain ⟨g,t⟩ := P.reduce_word h v (𝟙 B)
  rw [P.word.map_id,Category.comp_id] at t
  exact ⟨g,t.symm⟩

theorem vertical_words : (Vertical.equivalences I).IsInvertedBy P.word :=
  fun _ _ f e => P.word_inverts f (P.contains_vertical f e)

def componentsToWords (A : Full I) (h : P.models B) :
    π₀ (Mapping A B) ≃ P.ambient.loc.Hom A B :=
  Equiv.ofBijective ((Vertical.through P.word P.vertical_words).map
      (X := (project I).obj A) (Y := (project I).obj B)) (by
    constructor
    · intro u v e
      obtain ⟨f,rfl⟩ := (project I).map_surjective (X := A) (Y := B) u
      obtain ⟨g,rfl⟩ := (project I).map_surjective (X := A) (Y := B) v
      erw [Vertical.through_map _ _ f,Vertical.through_map _ _ g] at e
      exact (P.equal_words h f g).mp e
    intro w
    obtain ⟨f,rfl⟩ := P.reduce A h w
    exact ⟨(project I).map f,Vertical.through_map P.word P.vertical_words f⟩)

theorem componentsToWords_map (h : P.models B) (f : A ⟶ B) :
    P.componentsToWords A h (component f) = P.ambient.embed.map f :=
  Vertical.through_map P.word P.vertical_words f

end Presented
end
end WeakUnits.Geometry.Sites
