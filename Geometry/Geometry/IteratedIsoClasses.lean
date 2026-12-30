module
public import Geometry.IteratedHomClasses

@[expose] public section

/-! # The next quotient is the set of isomorphism classes of the ordinary truncation -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
open Tamsamani.Transfer
namespace Level
variable (L : Level n) {X Y : L.Stage}
def classOf (X : L.Stage) (x : L.ordinary X) :
    L.successor.classes.obj X :=
  cl (expand (L.encode.obj X).obj) x.val

theorem classes_surjective (X : L.Stage) : Function.Surjective (L.classOf X) := by
  intro z
  obtain ⟨x,rfl⟩ := Quotient.exists_rep z
  exact ⟨⟨x⟩,rfl⟩

theorem classes_equal (x y : L.ordinary X) :
    L.classOf X x = L.classOf X y ↔ Nonempty (x ≅ y) := by
  refine cl_eq.trans ((isomorphic (OrdinaryShadow.valid (L.encode.obj X)) x.val y.val).trans ?_)
  constructor
  · rintro ⟨u⟩
    exact ⟨Categories.iso u⟩
  rintro ⟨e⟩
  exact ⟨⟨e.hom,e.inv,e.hom_inv_id,e.inv_hom_id⟩⟩

theorem class_map (f : X ⟶ Y) (x : L.ordinary X) :
    L.successor.classes.map f (L.classOf X x) = L.classOf Y ((L.truncation f).obj x) := rfl

theorem class_quotient (X : L.Stage) {B : Type} (g : L.ordinary X → B)
    (h : ∀ x y, Nonempty (x ≅ y) → g x = g y) :
    ∃! G : L.successor.classes.obj X → B, ∀ x, G (L.classOf X x) = g x := by
  refine ⟨Quotient.lift (fun x => g ⟨x⟩) (fun x y u =>
    h _ _ ((L.classes_equal (X := X) ⟨x⟩ ⟨y⟩).mp (Quotient.sound u))),fun x => rfl,?_⟩
  intro G p
  funext a
  obtain ⟨x,rfl⟩ := L.classes_surjective X a
  exact p x

end Level

def base_classes (A : Type) : A ≃ initial.classes.obj A :=
  Equiv.ofBijective (fun a => cl (expand (discreteSets.obj A).obj) a)
    ⟨fun _ _ h => cl_eq.mp h,fun x => Quotient.exists_rep x⟩

end
end WeakUnits.Geometry.Multi.Iteration.Iterated
