module
public import Geometry.PresheafCylinder
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Localization.Composition

@[expose] public section

/-! # Localization at the homotopy equivalences of simplicial presheaves -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site SSet
variable {I : Theta.Cat} {A B C D : Full I}

open Positive.Outer.Action (first time)
open Pasting.Track (maximum max_zero max_one)

namespace Vertical

universe w z

variable {T : Type w} [Category.{z} T] (F : Full I ⥤ T)
    (h : (equivalences I).IsInvertedBy F)

def through (h : (equivalences I).IsInvertedBy F) : Ho I ⥤ T where
  obj X := F.obj X.val
  map {X Y} f := F.map ((project I).preimage (X := X.val) (Y := Y.val) f)
  map_id X := by
    refine Eq.trans (descends F h (g := 𝟙 X.val) ?_) (F.map_id _)
    erw [(project I).map_preimage,(project I).map_id]
    rfl
  map_comp {X Y Z} f g := by
    rw [← F.map_comp]
    apply descends F h
    erw [(project I).map_comp,(project I).map_preimage,(project I).map_preimage,(project I).map_preimage]
    rfl

theorem through_map (f : A ⟶ B) : (through F h).map ((project I).map f) = F.map f :=
  descends F h ((project I).map_preimage _)

theorem strict (F : Full I ⥤ T) (h : (equivalences I).IsInvertedBy F) :
    (project I) ⋙ through F h = F :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (through_map F h f))

theorem determined (F G : Ho I ⥤ T) (e : (project I) ⋙ F = (project I) ⋙ G) : F = G := by
  refine CategoryTheory.Functor.ext (fun X => Functor.congr_obj e X.val) ?_
  rintro ⟨A⟩ ⟨B⟩ f
  obtain ⟨g,rfl⟩ := (project I).map_surjective (X := A) (Y := B) f
  exact Functor.congr_hom e g

def universalProjection (T : Type w) [Category.{z} T] :
    CategoryTheory.Localization.StrictUniversalPropertyFixedTarget (project I) (equivalences I) T where
  inverts := projects I
  lift := through
  fac := strict
  uniq := determined

instance : (project I).IsLocalization (equivalences I) :=
  Functor.IsLocalization.mk' _ _ (universalProjection _) (universalProjection _)

end Vertical
end
end WeakUnits.Geometry.Sites
