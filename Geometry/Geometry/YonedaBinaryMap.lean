module
public import Geometry.ActualBinaryDomain

@[expose] public section

/-! # Identification of the inclusion with the named subfunctor of a representable -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Inert
variable {C : Theta.Cat} {W : Wide C} {d : ℕ}
open Pasting (KanObject HEquiv)
open PureSite
variable {x : Pos W} {A : Part (yo (C := Augmented.cat W) (some x))}

abbrev discreteValues := CategoryTheory.Functor.const (C := Type) SimplexCategoryᵒᵖ

abbrev disk (x : Pos W) : PositiveDiagram W :=
  CategoryTheory.yoneda.obj x ⋙ discreteValues

abbrev withValues (P : Subfunctor (CategoryTheory.yoneda.obj x)) : PositiveDiagram W :=
  P.toFunctor ⋙ discreteValues

abbrev actualInclusion (P : Subfunctor (CategoryTheory.yoneda.obj x)) :
    withValues P ⟶ disk x := CategoryTheory.Functor.whiskerRight P.ι discreteValues

def faceIso (A : Part (yo (C := Augmented.cat W) (some x))) :
    domain A ≅ withValues (face A) := Iso.refl _

def fullIso (x : Pos W) :
    domain (full (yo (C := Augmented.cat W) (some x))) ≅ disk x :=
  NatIso.ofComponents (fun y => NatIso.ofComponents (fun _ =>
    (show {_f : y.unop ⟶ x // True} ≃ (y.unop ⟶ x) from
      ⟨Subtype.val,fun f => ⟨f,trivial⟩,fun _ => rfl,fun _ => rfl⟩).toIso) (fun _ => rfl))
    (fun _ => rfl)

theorem compare_inclusion (A : Part (yo (C := Augmented.cat W) (some x))) :
    includePart (top A) ≫ (fullIso x).hom =
      (faceIso A).hom ≫ actualInclusion (face A) := rfl

end Inert
end
end WeakUnits.Geometry.Sites
