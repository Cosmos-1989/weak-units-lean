module
public import Geometry.EnrichedBoundaryTheorem
public import WeakUnits.FixedBoundaryEquations

@[expose] public section

/-! # Four operations on components taken after fixing the boundary -/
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

abbrev Parts (p : Ends B) := π₀ (piece a p.pair)
abbrev Match (i : Fin 4) (p q r : Ends B) := Rule (skeleton a f k) i p q r

def compose (h : Match a f k i p q r) (u : Parts a p) (v : Parts a q) : Parts a r :=
  (fibre a f k r).symm (h.mul (fibre a f k p u) (fibre a f k q v))

theorem fibre_compose (h : Match a f k i p q r) (u : Parts a p) (v : Parts a q) :
    fibre a f k r (compose a f k h u v) = h.mul (fibre a f k p u) (fibre a f k q v) :=
  (fibre a f k r).apply_symm_apply _

theorem compose_iff (h : Match a f k i p q r) (u : Parts a p) (v : Parts a q) (c : Parts a r) :
    compose a f k h u v = c ↔
      Globes.productAt 4 4 i.val (four a f k) (fibre a f k p u).val
        (fibre a f k q v).val (fibre a f k r c).val := by
  rw [h.unique,← fibre_compose]
  exact (fibre a f k r).injective.eq_iff.symm

theorem component_assoc (l : Match a f k i p q x) (m : Match a f k i q r y)
    (u : Match a f k i x r o) (v : Match a f k i p y o)
    (c : Parts a p) (d : Parts a q) (e : Parts a r) :
    compose a f k u (compose a f k l c d) e = compose a f k v c (compose a f k m d e) := by
  apply (fibre a f k o).injective
  simp only [fibre_compose]
  exact Rule.assoc l m u v _ _ _

theorem component_interchange (ij : i < j)
    (l : Match a f k j p q x) (m : Match a f k j r t y)
    (g : Match a f k i p r z) (h : Match a f k i q t w)
    (u : Match a f k i x y o) (v : Match a f k j z w o)
    (c : Parts a p) (d : Parts a q) (e : Parts a r) (b : Parts a t) :
    compose a f k u (compose a f k l c d) (compose a f k m e b) =
      compose a f k v (compose a f k g c e) (compose a f k h d b) := by
  apply (fibre a f k o).injective
  simp only [fibre_compose]
  exact Rule.interchange ij l m g h u v _ _ _ _

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched
