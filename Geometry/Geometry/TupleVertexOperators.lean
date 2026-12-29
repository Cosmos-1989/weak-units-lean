module
public import Geometry.TupleRowOperators

@[expose] public section

/-! # Naturality of the restrictions and of the selected points in the vertex products -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane laneMap move move_id move_comp move_natural)
open Theta.Positive.Unital.Ordinal (atVertex)
variable {I : Theta.Cat}
namespace Index
variable {x y z : Index I} {U V : Full (delta I)} {l m n : ℕ}

def onVertices (f : x ⟶ y) : vertices x.base x.len ⟶ vertices y.base y.len :=
  Pi.lift (fun j => proj x.base x.len (atVertex (opMap f) j) ≫ transport (underlying f) 0)

theorem onVertices_proj (f : x ⟶ y) (j : Fin (y.len+1)) :
    onVertices f ≫ proj y.base y.len j =
      proj x.base x.len (atVertex (opMap f) j) ≫ transport (underlying f) 0 := by
  simp [onVertices,proj]

theorem onVertices_id (x : Index I) : onVertices (𝟙 x) = 𝟙 _ := by
  apply Pi.hom_ext
  intro j
  rw [onVertices_proj,Category.id_comp]
  change proj x.base x.len j ≫ 𝟙 _ = _
  rw [Category.comp_id]

theorem onVertices_comp (f : x ⟶ y) (g : y ⟶ z) :
    onVertices (f ≫ g) = onVertices f ≫ onVertices g := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc,onVertices_proj,onVertices_proj,← Category.assoc,
    onVertices_proj,Category.assoc]
  rfl

theorem evaluation (f : x ⟶ y) :
    onRow f ≫ evaluate y.base y.len = evaluate x.base x.len ≫ onVertices f := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc,evaluate_node,Category.assoc,onVertices_proj,← Category.assoc,
    evaluate_node,onRow_node]

theorem point_at (f : x ⟶ y) (j : Fin (y.len+1)) :
    constant x.base x.points (atVertex (opMap f) j) ≫ transport (underlying f) 0 =
      constant y.base y.points j := by
  apply read_injective
  apply Transform.ext
  intro t n a
  let p := readMap (underlying f)
  let b := x.points (atVertex (opMap f) j)
  exact ((laneMap p 0).val t).natural (Pasting.Arrow.drop n) (Tuple.entry _ t b) |>.trans
    (congrArg (fun w => ((read y.base).obj (0,t)).constant w n)
      (((laneMap p 0).natural (I.last t) b).trans
        (congrArg (Tuple.entry (read y.base) t) (fixed f j))))

theorem point (f : x ⟶ y) :
    tuplePoint x.base x.points ≫ onVertices f = tuplePoint y.base y.points := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc,onVertices_proj,← Category.assoc,coordinate,coordinate,point_at]

end Index
end
end WeakUnits.Geometry.Sites.InnerTuples
