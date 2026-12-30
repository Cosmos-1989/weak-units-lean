module
public import Geometry.IteratedEndpointProduct

@[expose] public section

/-! # The endpoint map is induced by the original vertex operators -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
open Tamsamani.Transfer
namespace Level
variable (L : Level n) {X Y : L.Stage}
variable (X : L.Stage) (m : ℕ)

def endpoints : X.obj.obj (op ⦋m⦌) ⟶ L.tuples X m :=
  (L.atDegree X m).inv ≫ L.view.strictInv.map (Ends.endpoints (L.inside X) m)

def point (x : L.ordinary X) : L.one ⟶ X.obj.obj (op ⦋0⦌) :=
  L.view.strictInv.map (Ends.point (L.inside X) x.val) ≫ (L.atDegree X 0).hom

def named (t : Fin (m+1) → L.ordinary X) : L.one ⟶ L.tuples X m :=
  L.view.strictInv.map (Ends.named (L.inside X) (m := m) (fun i => (t i).val))

theorem endpoints_vertex (i : Fin (m+1)) :
    L.endpoints X m ≫ L.vertex X m i = X.obj.map (Large.simplex (Delta.point i)).op := by
  unfold endpoints vertex
  rw [Category.assoc,← Category.assoc (L.view.strictInv.map _),← L.view.strictInv.map_comp]
  exact (Iso.inv_comp_eq _).mpr (L.operators X _)

theorem named_vertex (t : Fin (m+1) → L.ordinary X) (i : Fin (m+1)) :
    L.named X m t ≫ L.vertex X m i = L.point X (t i) := by
  unfold named vertex
  rw [← Category.assoc,← L.view.strictInv.map_comp]
  rfl

theorem endpoints_unique (f : X.obj.obj (op ⦋m⦌) ⟶ L.tuples X m)
    (h : ∀ i, f ≫ L.vertex X m i = X.obj.map (Large.simplex (Delta.point i)).op) :
    f = L.endpoints X m :=
  Fan.IsLimit.hom_ext (L.tupleLimit X m) _ _ fun i =>
    (h i).trans (L.endpoints_vertex X m i).symm

end Level
end
end WeakUnits.Geometry.Multi.Iteration.Iterated
