module
public import Geometry.PresentedDiagrams

@[expose] public section

/-! # Reflective localization of a presented class on components -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
variable {I : Theta.Cat} {A B T : Full I}

namespace Presented
variable (P : Presented I)

theorem pre_bijective (a : A ⟶ B) (k : Pasting.HEquiv ((readMap a).into (read T))) :
    Function.Bijective (fun f : (project I).obj B ⟶ (project I).obj T => (project I).map a ≫ f) := by
  constructor
  · intro f g e
    obtain ⟨v,rfl⟩ := (project I).map_surjective f
    obtain ⟨w,rfl⟩ := (project I).map_surjective g
    exact (same (f := v) (g := w)).mpr (k.one
      ((same (f := a ≫ v) (g := a ≫ w)).mp e))
  intro f
  obtain ⟨v,rfl⟩ := (project I).map_surjective f
  obtain ⟨s,e⟩ := k.onto (readMap v).plain
  rw [← Transform.plain_forget s] at e
  let w := maps B T (Transform.forget s)
  exact ⟨(project I).map w,(same (f := a ≫ w) (g := v)).mpr e⟩

theorem unique_extension (A : Full I) (k : P.models T) :
    Function.Bijective (fun f : (project I).obj (P.replacement.obj A) ⟶ (project I).obj T =>
      (project I).map (P.unit.app A) ≫ f) :=
  pre_bijective _ (P.theory.unit_local _ _ ((P.agrees.objects _).mp k))

def objects : ObjectProperty (Ho I) := fun X => P.models X.val

abbrev Local := P.objects.FullSubcategory
abbrev inclusion : P.Local ⥤ Ho I := P.objects.ι

def asLocal (X : Ho I) : P.Local :=
  ⟨(project I).obj (P.replacement.obj X.val),P.replaced X.val⟩

def bijection (X : Ho I) (Y : P.Local) :
    (P.asLocal X ⟶ Y) ≃ (X ⟶ P.inclusion.obj Y) :=
  P.objects.fullyFaithfulι.homEquiv.trans
    (Equiv.ofBijective _ (P.unique_extension X.val (T := Y.obj.val) Y.property))

theorem natural_right (X : Ho I) (Y Y' : P.Local) (g : Y ⟶ Y') (h : P.asLocal X ⟶ Y) :
    P.bijection X Y' (h ≫ g) = P.bijection X Y h ≫ P.inclusion.map g :=
  (Category.assoc ((project I).map (P.unit.app X.val)) h.hom g.hom).symm

def reflectHo : Ho I ⥤ P.Local :=
  CategoryTheory.Adjunction.leftAdjointOfEquiv (G := P.inclusion) P.bijection P.natural_right

def adjunction : P.reflectHo ⊣ P.inclusion :=
  CategoryTheory.Adjunction.adjunctionOfEquivLeft (G := P.inclusion) P.bijection P.natural_right

def localEquivalences : MorphismProperty (Ho I) :=
  (MorphismProperty.isomorphisms _).inverseImage (P.reflectHo)

instance : P.reflectHo.IsLocalization (P.localEquivalences) :=
  P.adjunction.isLocalization

abbrev realize : Full I ⥤ P.Local := project I ⋙ P.reflectHo

theorem reflect_map (a : A ⟶ B) :
    P.inclusion.map (P.realize.map a) = (project I).map (P.replacement.map a) := by
  apply (P.unique_extension A (P.replaced B)).injective
  let X := (project I).obj A
  let Y := (project I).obj B
  let b := P.bijection X (P.asLocal Y)
  have eq := b.apply_symm_apply ((project I).map a ≫ P.bijection Y (P.asLocal Y) (𝟙 _))
  refine eq.trans ?_
  change (project I).map a ≫ (project I).map (P.unit.app B) ≫ 𝟙 _ =
    (project I).map (P.unit.app A) ≫ (project I).map (P.replacement.map a)
  rw [Category.comp_id]
  exact ((project I).map_comp _ _).symm.trans
    ((congrArg (project I).map (P.unit.naturality a)).trans ((project I).map_comp _ _))

theorem test_iff (a : A ⟶ B) : P.tested a ↔ IsIso (P.realize.map a) := by
  have h : P.tested a ↔ IsIso (P.inclusion.map (P.realize.map a)) := by
    rw [P.reflect_map]
    exact (P.detect a).trans (invertible _ (P.agrees.fibrant (P.replaced A)) (P.agrees.fibrant (P.replaced B)))
  exact h.trans ⟨fun k => isIso_of_reflects_iso _ (P.inclusion),fun k => P.inclusion.map_isIso _⟩

theorem contains_vertical : Vertical.equivalences I ≤ P.tested :=
  fun _ _ f e => (P.test_iff f).mpr
    (let _ : IsIso ((project I).map f) := Vertical.projects _ f e
     P.reflectHo.map_isIso _)

theorem contains_local : P.localEquivalences ≤ P.tested.map (project I) := by
  rintro ⟨R⟩ ⟨S⟩ g d
  obtain ⟨f,rfl⟩ := (project I).map_surjective (X := R) (Y := S) g
  exact P.tested.map_mem_map (project I) f ((P.test_iff f).mpr d)

instance : P.realize.IsLocalization (P.tested) :=
  Functor.IsLocalization.comp (project I) (P.reflectHo) (Vertical.equivalences I)
    (P.localEquivalences) (P.tested) (fun _ _ f e => (P.test_iff f).mp e)
    (P.contains_vertical) (P.contains_local)

def standard : P.tested.Localization ≌ P.Local :=
  CategoryTheory.Localization.equivalenceFromModel (P.realize) (P.tested)

end Presented
end
end WeakUnits.Geometry.Sites
