module
public import Geometry.IndividualCylinders
public import WeakUnits.EnrichedYoneda

@[expose] public section

/-! # Enriched Yoneda and the restriction from each individual cylinder -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

def asIso {K L : Pasting.Simp} (e : Pasting.SimpIso K L) : diagram K ≅ diagram L where
  hom := arrow e.to
  inv := arrow e.inv
  hom_inv_id := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun t => e.left t
  inv_hom_id := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun t => e.right t

def eval (x : C.Obj) (F : Full C) :
    Mapping (simplicial (yo x).const) F ≅ F.obj (op x) :=
  asIso (Positive.Entire.yoneda x (read F)) ≪≫ counit _

def globeArrow {x y : C.Obj} (f : C.hom x y) : NatMap (yo x) (yo y) :=
  ⟨fun g => C.mul g f,fun k g => C.assoc k g f⟩

theorem natural_eval {x y : C.Obj} (f : C.hom x y) (F : Full C) :
    pre (transform (globeArrow f).const) F ≫ (eval x F).hom =
      (eval y F).hom ≫ F.map (opHom f) := by
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro r
  change ((r : Transform ((yo y).const.tensor (Pasting.simplex m.unop.len)) (read F)).val x).app
    (C.mul (C.unit x) f,Pasting.Arrow.ident _) =
      ((read F).act f).app ((r.val y).app (C.unit y,Pasting.Arrow.ident _))
  rw [C.left]
  conv_lhs => rw [← C.right f]
  exact r.natural f (C.unit y,Pasting.Arrow.ident _)

theorem degeneracy (a : A.Idx) (F : Full C) :
    pre (individual A a) F ≫ (eval (high A a) F).hom =
      (eval (low A a) F).hom ≫ F.map (opHom (B.arrow a.1)) :=
  natural_eval (B.arrow a.1) F

theorem comparison_at (a : A.Idx) {F : Full C} (h : Fibrant F) :
    Small.weak (pre (Cylinder.project (individual A a)) F) ∧
    pre (Cylinder.project (individual A a)) F ≫ pre (Cylinder.base (individual A a)) F ≫
      (eval (high A a) F).hom =
        (eval (low A a) F).hom ≫ F.map (opHom (B.arrow a.1)) := by
  obtain ⟨p,q⟩ := Cylinder.restriction (individual A a) h
  refine ⟨p,?_⟩
  erw [← Category.assoc,q]
  exact degeneracy A a F

end Cylinders
end
end WeakUnits.Geometry.Sites
