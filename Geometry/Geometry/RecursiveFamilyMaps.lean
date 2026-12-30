module
public import Geometry.RecursiveCoproductPreservation

@[expose] public section

/-! # Small families of recursive equivalences and their object classes -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace OrdinaryShadow
open Spine Ends
variable {I : Type}

variable {X Y : I → Models n} (u : ∀ i, X i ⟶ Y i)

def componentMap : family X ⟶ family Y :=
  collect Y (fun i => Ends.evaluation X i ≫ u i)

theorem component_commutes (i : I) :
    componentMap u ≫ Ends.evaluation Y i = Ends.evaluation X i ≫ u i := rfl

theorem product_equivalence (w : ∀ i, maps n (u i).hom) :
    maps n (componentMap u).hom :=
  SmallProducts.preserve (B := fun i => expand (Y i).obj)
    (fun i => (tuples_iff _).mp (Y i).property) (fun i => expandMap (u i).hom) w

theorem class_product_naturality (x : (classes n).obj (family X)) :
    productIso Y ((classes n).map (componentMap u) x) =
      fun i => (classes n).map (u i) (productIso X x i) := by
  funext i
  change (classes n).map (Ends.evaluation Y i) ((classes n).map (componentMap u) x) =
    (classes n).map (u i) ((classes n).map (Ends.evaluation X i) x)
  exact ConcreteCategory.congr_hom (((classes n).map_comp _ _).symm.trans
    ((congrArg (classes n).map (component_commutes u i)).trans ((classes n).map_comp _ _))) x

def sumMap : disjoint X ⟶ disjoint Y :=
  desc X (fun i => u i ≫ inject Y i)

theorem sum_equivalence :
    maps n (sumMap u).hom ↔ ∀ i, maps n (u i).hom :=
  (sum_iff (sumSplit (fun i => expand (X i).obj)) (sumSplit (fun i => expand (Y i).obj))
    (fun i => expandMap (u i).hom) (expandMap (sumMap u).hom) (fun _ {_ _} _ => rfl)).symm

theorem class_sum_naturality (i : I) (x : (classes n).obj (X i)) :
    (classes n).map (sumMap u) (sumIso X ⟨i,x⟩) =
      sumIso Y ⟨i,(classes n).map (u i) x⟩ := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep x
  rfl

end OrdinaryShadow
end
end WeakUnits.Geometry.Multi.Iteration
