module
public import Geometry.RowDetection

@[expose] public section

/-! # An outer row equivalence is detected on the fixed or derived tuple fibres -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
local instance modelForRowEquivalenceTest : ModelCategory SSet.{0} := KanQuillen.model
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane)
open MarkedCompletion
open Presented (fibrantDiagrams)
namespace Detection
variable {I : Theta.Cat} {U V : Full (delta I)}
variable (Y : Full (delta I)) (m : ℕ) (a : (Shape I)ᵒᵖ)

open Index (transport atTuple along onFibre onDerived)
open Prolong.Full (Regular)

variable (p : U ⟶ V)

abbrev mapped {l : ℕ} (z : Tuple.Points (read U) l) :=
  along p (show Tuple.send (readMap p) z = _ from rfl)

abbrev vertexMap : vertices U m ⟶ vertices V m :=
  Limits.Pi.map (f := fun _ : Fin (m+1) => row U 0) (g := fun _ => row V 0) (fun _ => transport p 0)

theorem square :
    transport p m ≫ evaluate V m = evaluate U m ≫ vertexMap m p := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc,evaluate_node,Category.assoc,vertexMap,Limits.Pi.map_π]
  rw [← Category.assoc,show evaluate U m ≫ Pi.π _ j = _ from evaluate_node U m j]
  exact (Index.commute p (Pasting.Arrow.pick j)).symm

set_option maxHeartbeats 650000 in
theorem strict_iff (h : Regular (read U)) (k : Fibrant V)
    (w : pointwise I (transport p 0)) :
    pointwise I (transport p m) ↔
      ∀ z : Tuple.Points (read U) m, pointwise I (onFibre (mapped p z)) := by
  have t : Fibrant U := (fibrant_iff _).mpr h.injective
  refine ⟨fun e z => (Index.two_rows p (u := z) rfl t k e w).1,fun e => ?_⟩
  refine recover h k _ _ (square m p) (Index.product_weak _ t k (fun _ => w)) ?_
  intro z
  refine ⟨Tuple.send (readMap p) z,?_,onFibre (mapped p z),?_,e z⟩
  · have d := Index.point (mapped p z)
    rw [mapped,Index.along_vertices] at d
    exact d
  have c : Index.onRow (mapped p z) = transport p m := by
    change Index.restrict U (Pasting.Arrow.ident m) ≫ transport p m = _
    rw [Index.restrict_id,Category.id_comp]
  rw [← c]
  exact Index.onFibre_forget (mapped p z)

theorem derived_iff (h : Regular (read U)) (k : Fibrant V)
    (w : pointwise I (transport p 0)) :
    pointwise I (transport p m) ↔
      ∀ z : Tuple.Points (read U) m, pointwise I (onDerived (mapped p z)) := by
  rw [strict_iff m p h k w]
  exact forall_congr' fun z => (Index.derived_weak_iff (mapped p z)
    ((fibrant_iff U).mpr h.injective) k).symm

end Detection
end
end WeakUnits.Geometry.Sites.InnerTuples
