module
public import Geometry.LocalizedAssociativity
public import WeakUnits.NaturalIdentityLaws

@[expose] public section

/-! # Recognition by identity arrows in the localized homotopy category -/
namespace WeakUnits.Geometry.Units.Local
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Cells Cells.Native Cells.Native.Tower Cells.Native.Tower.Coord
open Cells.Native.Tower.Tensor
open Categories (Base weak)
open Sites (simplicial transform pointwise_fibrant)
open Sites.Presented (completeTheta allTheta)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open WeakUnits.Geometry.Localization (quasi quasiUnit intoHo exact_marks iso_edge saturated_presheaves)
variable {n : ℕ} {M N : Pre (theta n)}
variable {B : Type} {d w : ℕ} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open Coherent (H Choices)
open RealizedProduct (underlying fixed)

open RealizedProduct (Same)

def Identity (c : Outer.CompleteSegal M) (f : Transform M M) : Prop :=
  (intoHo (allTheta n)).map (arrow c c f) = 𝟙 _

theorem identity_class (c : Outer.CompleteSegal M) (f : Transform M M) :
    Identity c f ↔ Same f (Transform.id _) := by
  have e : arrow c c (Transform.id _) = 𝟙 (object c) := rfl
  rw [← local_eq c c,e,CategoryTheory.Functor.map_id]
  rfl

variable (r : U.Recursive) (p : U.layer.X (bd x x))
include r

theorem weak_identity :
    WeakUnit D p ↔ (∀ y, Identity (homComplete U x y) (Coherent.left D p y)) ∧
      ∀ y, Identity (homComplete U y x) (Coherent.right D p y) := by
  simp only [identity_class]
  exact Coherent.identity_iff D r p

theorem every_choice :
    WeakUnit D p ↔ (∀ y (z : (Choices D x x y).obj 0),
      Identity (homComplete U x y) ((insertLeft U p y).thenMap (underlying z))) ∧
      ∀ y (z : (Choices D y x x).obj 0),
        Identity (homComplete U y x) ((insertRight U p y).thenMap (underlying z)) := by
  simp only [identity_class]
  have l y (z : (Choices D x x y).obj 0) :
      Same ((insertLeft U p y).thenMap (underlying z)) (Coherent.left D p y) :=
    Coherent.restricts D x x y z (insertLeft U p y)
  have u y (z : (Choices D y x x).obj 0) :
      Same ((insertRight U p y).thenMap (underlying z)) (Coherent.right D p y) :=
    Coherent.restricts D y x x z (insertRight U p y)
  rw [Coherent.identity_iff D r p]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun y z => (l y z).trans (a y),fun y z => (u y z).trans (b y)⟩
  rintro ⟨a,b⟩
  exact ⟨fun y => (l y (Coherent.realizes D x x y).choose).symm.trans (a y _),
    fun y => (u y (Coherent.realizes D y x x).choose).symm.trans (b y _)⟩

end
end WeakUnits.Geometry.Units.Local
