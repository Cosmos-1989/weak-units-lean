module
public import Geometry.ComponentWitnesses

@[expose] public section

/-! # Products on fibre components, independent of the choice of strictification -/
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
variable {i : Fin 4} {p q r : Ends B}
open StrictTower.Globes (forkShape forkLeg)

include f k in
theorem required (i : Fin 4) {c : Parts a p} {d : Parts a q} {u : Parts a r}
    (t : Diagram a i c d u) : Ends.Product i p q r :=
  (rule_iff (skeleton a f k)).mp (rule_of_product ((diagram_product a f k i c d u).mp t))

include f k in
theorem matching (i : Fin 4) (c : Parts a p) (d : Parts a q) :
    Ends.Fits i p q ↔ ∃! r : Ends B, ∃ u : Parts a r, Diagram a i c d u := by
  constructor
  · intro h
    obtain ⟨r,g⟩ := (Ends.fits_iff i p q).mp h
    refine ⟨r,((prescribed_iff a f k i r c d).mpr g).exists,?_⟩
    rintro r' ⟨u,t⟩
    exact (required a f k i t).unique g
  rintro ⟨r,⟨u,t⟩,_⟩
  exact (Ends.fits_iff i p q).mpr ⟨r,required a f k i t⟩

/-- Specification without using a realization, or a choice of the
strictification of the nerve. -/
def operation (h : Ends.Product i p q r) (c : Parts a p) (d : Parts a q) : Parts a r :=
  ((prescribed_iff a f k i r c d).mpr h).exists.choose

theorem operation_iff (h : Ends.Product i p q r) (c : Parts a p) (d : Parts a q) (u : Parts a r) :
    operation a f k h c d = u ↔ Diagram a i c d u := by
  have g := (prescribed_iff a f k i r c d).mpr h
  exact ⟨fun e => e ▸ (show Diagram a i c d (operation a f k h c d) from g.exists.choose_spec),
    g.unique g.exists.choose_spec⟩

theorem strict_operation (h : Ends.Product i p q r) (c : Parts a p) (d : Parts a q) :
    operation a f k h c d = compose a f k ((rule_iff _).mpr h) c d :=
  (operation_iff a f k h c d _).mpr ((compose_diagram a f k h c d _).mp rfl)

theorem natural_operation (g : (strict 3).Hom B B') (v : Transform T U)
    (e : a.thenMap (v.pull (Reduction.top 3).i) = ((shapes 3).map g).const.thenMap b)
    (h : Ends.Product i p q r) (c : Parts a p) (d : Parts a q) :
    move a b g v e r (operation a f k h c d) =
      operation b f' k' (Ends.Product.image g h)
        (move a b g v e p c) (move a b g v e q d) := by
  rw [strict_operation,strict_operation]
  exact move_compose a b f k f' k' g v e _ _ _

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched
