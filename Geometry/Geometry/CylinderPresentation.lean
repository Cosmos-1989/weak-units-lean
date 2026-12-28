module
public import Geometry.MappingYoneda

@[expose] public section

/-! # The cylinder formula with mapping spaces, cofibrations and the specified degeneracies -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

def presentation : pushout (chosen A) (starts A) ≅ simplicial A.attach :=
  (attached A).flip.isoPushout.symm

theorem along_original : pushout.inl _ _ ≫ (presentation A).hom = transform A.inclusion :=
  (attached A).flip.inl_isoPushout_inv

theorem along_pieces : pushout.inr _ _ ≫ (presentation A).hom = pieces A :=
  (attached A).flip.inr_isoPushout_inv

structure Formula : Prop where
  single : ∀ a : A.Idx, Shapes (endpoint (cells (high A) a) 1) (individual A a)
    (Cylinder.side (individual A a)) (Cylinder.cap (individual A a))
  base : ∀ a : A.Idx, CategoryTheory.Mono (Cylinder.base (individual A a))
  aggregate : CategoryTheory.Mono (starts A)
  pushout : Shapes (chosen A) (starts A) (transform A.inclusion) (pieces A)
  original : CategoryTheory.Mono (transform A.inclusion)
  pullback : ∀ T, Fibrant T →
    FibrantSquare (pre (pieces A) T) (pre (transform A.inclusion) T)
      (pre (starts A) T) (pre (chosen A) T)
  degeneracies : ∀ T, Fibrant T → ∀ a : A.Idx,
    Small.weak (pre (Cylinder.project (individual A a)) T) ∧
      pre (Cylinder.project (individual A a)) T ≫ pre (Cylinder.base (individual A a)) T ≫
        (eval (high A a) T).hom =
          (eval (low A a) T).hom ≫ T.map (opHom (B.arrow a.1))

theorem formula : Formula A :=
  ⟨fun _ => shapes (Cylinder.square _),fun _ => Cylinder.mono _,starts_mono A,
    shapes (attached A).flip,inclusion_mono A,fun _ h => gluing A h,fun _ h a => comparison_at A a h⟩

end Cylinders
end
end WeakUnits.Geometry.Sites
