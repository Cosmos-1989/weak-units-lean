module
public import Geometry.CylinderMonomorphism

@[expose] public section

/-! # Equivalence of simultaneous gluing and gluing in two stages -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

namespace Cylinder
variable {F G H : Full C} (f : F ⟶ G)

variable {f} {a : F ⟶ H} {Z : Full C} {r : interval F ⟶ Z} {d : H ⨿ G ⟶ Z}
    (w : IsPushout (inclusions F) (coprod.map a f) r d)

include w in
theorem first : endpoint F 0 ≫ r = a ≫ coprod.inl ≫ d := by
  have e := congrArg (fun t => coprod.inl ≫ t) w.w
  unfold inclusions at e
  rwa [coprod.inl_desc_assoc,coprod.inl_map_assoc] at e

include w in
theorem second : endpoint F 1 ≫ r = f ≫ coprod.inr ≫ d := by
  have e := congrArg (fun t => coprod.inr ≫ t) w.w
  unfold inclusions at e
  rwa [coprod.inr_desc_assoc,coprod.inr_map_assoc] at e

def factor : obj f ⟶ Z := pushout.desc r (coprod.inr ≫ d) (second w)

theorem iteration : IsPushout (base f) a (factor w) (coprod.inl ≫ d) := by
  apply IsPushout.mk'
  · unfold base side factor
    rw [Category.assoc,pushout.inl_desc]
    exact first w
  · intro E u v p q
    have h := congrArg (fun b => side f ≫ b) p
    have k := congrArg (fun b => cap f ≫ b) p
    unfold factor side at h
    unfold factor cap at k
    rw [pushout.inl_desc_assoc,pushout.inl_desc_assoc] at h
    rw [pushout.inr_desc_assoc,pushout.inr_desc_assoc] at k
    rw [Category.assoc,Category.assoc] at q
    exact w.hom_ext h (coprod.hom_ext q k)
  intro E u v p
  let l := side f ≫ u
  let m := coprod.desc v (cap f ≫ u)
  have e : inclusions F ≫ l = coprod.map a f ≫ m := by
    unfold inclusions l m
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc,coprod.inl_map_assoc,coprod.inl_desc,← Category.assoc]
      exact p
    rw [coprod.inr_desc_assoc,coprod.inr_map_assoc,coprod.inr_desc,
      ← Category.assoc,← Category.assoc]
    exact congrArg (fun k => k ≫ u) (square f).w
  refine ⟨w.desc l m e,?_,?_⟩
  · apply (square f).hom_ext
    · unfold factor side
      rw [pushout.inl_desc_assoc,w.inl_desc]
    unfold factor cap
    rw [pushout.inr_desc_assoc,Category.assoc,w.inr_desc]
    exact coprod.inr_desc _ _
  rw [Category.assoc,w.inr_desc]
  exact coprod.inl_desc _ _

end Cylinder
end Cylinders
end
end WeakUnits.Geometry.Sites
