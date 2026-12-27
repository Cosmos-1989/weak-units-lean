module
public import Geometry.ProductCoordinates
public import Geometry.PresheafModels
public import WeakUnits.DirectComparison

@[expose] public section

/-! # Transport of full relative subcategories along an isomorphism of categories -/

namespace WeakUnits.Geometry.Multi
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta.Positive.Rect (product)
variable {n : ℕ}

open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan (RelativeIso)
open Tamsamani (DetectsWeak)
open ObjectProperty (homMk)
variable {I J : Type 1} [Category.{0} I] [Category.{0} J]

def full (P : ObjectProperty I) (W : MorphismProperty I) : Relative.{1,0} where
  toCategory := Categories.read P.FullSubcategory
  weak f := W f.hom

variable (e : IsoCat I J) (P : ObjectProperty J) (W : MorphismProperty J)

def property : ObjectProperty I := fun X => P (e.functor.obj X)
abbrev pulled := full (property e P) (W.inverseImage e.functor)

def change : RelFun (pulled e P W) (full P W) where
  obj X := ⟨e.functor.obj X.obj,X.property⟩
  map f := homMk (e.functor.map f.hom)
  one X := ObjectProperty.hom_ext _ (e.functor.map_id X.obj)
  mul f g := ObjectProperty.hom_ext _ (e.functor.map_comp f.hom g.hom)
  weak _ h := h

theorem isomorphism : RelativeIso (change e P W) where
  injective {X Y} h :=
    ObjectProperty.FullSubcategory.ext (e.objEquiv.injective
      (congrArg (fun x : P.FullSubcategory => x.obj) h))
  surjective X := by
    obtain ⟨Y,d⟩ := e.objEquiv.surjective X.obj
    have a : property e P Y := (congrArg P d).mpr X.property
    exact ⟨⟨Y,a⟩,ObjectProperty.FullSubcategory.ext d⟩
  faithful {X Y _ _} h := ObjectProperty.hom_ext _ (e.functor.map_injective
    (congrArg (fun t : (full P W).Hom ((change e P W).obj X) ((change e P W).obj Y) => t.hom) h))
  full {_ _} h := ⟨homMk (e.functor.preimage h.hom),
    ObjectProperty.hom_ext _ (e.functor.map_preimage h.hom)⟩
  reflects _ h := h

variable {A B C : Relative.{1,0}} {U : RelFun A B} {V : RelFun B C}

theorem forward (d : RelativeIso U) : DiagramInverses U d.inverse := by
  unfold DiagramInverses
  rw [d.forward_inv,d.inv_forward]
  exact ⟨fun _ _ => .refl _,.refl _⟩

theorem detects (d : RelativeIso U) : DetectsWeak U :=
  fun f => ⟨d.reflects f,U.weak f⟩

theorem inverse_detects (d : RelativeIso U) : DetectsWeak d.inverse := by
  intro X Y f
  refine ⟨fun w => ?_,d.inverse.weak f⟩
  have h : B.weak ((d.inverse.follow U).map f) := U.weak _ w
  rw [d.inv_forward] at h
  exact h

theorem comp_detects (k : DetectsWeak U) (l : DetectsWeak V) : DetectsWeak (U.follow V) :=
  fun f => (l _).trans (k f)

theorem pull_laws (d : DetectsWeak U) (h : Rezk.WeakLaws B) : Rezk.WeakLaws A where
  compose {_ _ _ f g} a b := (d _).mp (by rw [U.mul]; exact h.compose ((d f).mpr a) ((d g).mpr b))
  cancel {_ _ _ f g} b c := (d _).mp
    (h.cancel ((d g).mpr b) ((U.mul f g) ▸ (d _).mpr c))

theorem pull_ids (d : DetectsWeak U) (h : Rezk.Kan.MG.Ids B) : Rezk.Kan.MG.Ids A :=
  fun x => (d _).mp (by rw [U.one]; exact h _)

end
end WeakUnits.Geometry.Multi
