module
public import Geometry.ComponentProducts

@[expose] public section

/-! # The geometric maps of prescribed fibres preserve all four products -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched
open CategoryTheory Opposite Limits SSet
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary
noncomputable section
variable {B B' : (strict 3).Obj} {T U : Pre (theta 4)}
  (a : Transform (N (n := 3) B).const (T.pull (Reduction.top 3).i))
  (b : Transform (N (n := 3) B').const (U.pull (Reduction.top 3).i))
  (f : SegalFibrant (Support.thetaSystem 4) T) (k : (topRim 3).ZeroFibres T)
  (f' : SegalFibrant (Support.thetaSystem 4) U) (k' : (topRim 3).ZeroFibres U)
open Prescribed (apex piece classify globe)
variable {i j : Fin 4} {p q r t x y z w o : Ends B}
variable (g : (strict 3).Hom B B') (v : Transform T U)
    (e : a.thenMap (v.pull (Reduction.top 3).i) = ((shapes 3).map g).const.thenMap b)

theorem include_natural (c : Globes.TopCells 3 B) :
    (Globes.cells 4 3).map (change a b f k f' k' g v e) (include₃ (skeleton a f k) c) =
      include₃ (skeleton b f' k') ((Globes.cells 3 3).map g c) := by
  have t := congrArg (fun u => NatMap.app (x := (topGlobe 3).obj) u ((Globes.globular 3 3).name c))
    (lower_natural a b f k f' k' g v e)
  erw [include₃,← (Globes.globular 4 3).post,include₃,Globes.Reading.natural_name]
  exact congrArg (Globes.globular 4 3).read t

include e in
theorem map_match (h : Match a f k i p q r) :
    Match b f' k' i (p.map g) (q.map g) (r.map g) :=
  Rule.image g (change a b f k f' k' g v e) h (include_natural a b f k f' k' g v e)

theorem move_compose (h : Match a f k i p q r) (c : Parts a p) (d : Parts a q) :
    move a b g v e r (compose a f k h c d) =
      compose b f' k' (map_match a b f k f' k' g v e h)
        (move a b g v e p c) (move a b g v e q d) := by
  apply (fibre b f' k' (r.map g)).injective
  apply Subtype.ext
  rw [← on_cells,fibre_compose,fibre_compose]
  exact Rule.image_mul g _ h _ (on_cells a b f k f' k' g v e p c)
    (on_cells a b f k f' k' g v e q d)

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched
