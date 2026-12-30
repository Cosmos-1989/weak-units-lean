module
public import Geometry.IteratedHomPullback
public import Geometry.RecursiveCoproductPreservation
public import Geometry.RecursiveProductPreservation
public import Mathlib.CategoryTheory.Adjunction.Limits

@[expose] public section

/-! # Object classes preserve small products and coproducts in the recursive category -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
open Tamsamani.Transfer
namespace Level
variable (L : Level n) {X Y : L.Stage}
def classes : L.Obj ⥤ Type := L.view ⋙ OrdinaryShadow.classes n

theorem inverts {A B : L.Obj} (p : A ⟶ B) (w : L.weak p) :
    IsIso (L.classes.map p) :=
  OrdinaryShadow.inverts (L.view.map p) ((L.marks p).mpr w)

variable {I : Type} (A : I → L.Obj)

def discreteIso :
    CategoryTheory.Discrete.functor (fun i => L.view.obj (A i)) ≅
      CategoryTheory.Discrete.functor A ⋙ L.view :=
  CategoryTheory.Discrete.natIso fun _ => Iso.refl _

theorem products : PreservesLimit (CategoryTheory.Discrete.functor A) L.classes := by
  have := OrdinaryShadow.preserves_product (fun i => L.view.obj (A i))
  have := preservesLimit_of_iso_diagram (OrdinaryShadow.classes n) (L.discreteIso A)
  unfold classes
  infer_instance

theorem coproducts : PreservesColimit (CategoryTheory.Discrete.functor A) L.classes := by
  have := OrdinaryShadow.preserves_coproduct (fun i => L.view.obj (A i))
  have := preservesColimit_of_iso_diagram (OrdinaryShadow.classes n) (L.discreteIso A)
  unfold classes
  infer_instance

def classIso :
    L.view.strictInv ⋙ L.classes ≅ OrdinaryShadow.classes n :=
  Functor.isoWhiskerRight (eqToIso L.view.asIsomorphism.counit_eq) (OrdinaryShadow.classes n)

end Level
end
end WeakUnits.Geometry.Multi.Iteration.Iterated
