module
public import Geometry.EnrichedBoundaryFibres

@[expose] public section

/-! # Both legs of the component construction commute with strict functors -/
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

variable (g : (strict 3).Hom B B') (v : Transform T U)
    (e : a.thenMap (v.pull (Reduction.top 3).i) = ((shapes 3).map g).const.thenMap b)

def change (e : a.thenMap (v.pull (Reduction.top 3).i) = ((shapes 3).map g).const.thenMap b) :
    (strict 4).Hom (four a f k) (four b f' k') :=
  (ambient a f k).map (ambient b f' k') (classesMap (Prescribed.change a b _ v e))

theorem below :
    (Prescribed.below a).hom ≫ (res (Reduction.top 3).i).whiskerLeft (projection a f k) =
      transform (skeleton a f k).to.const := by
  rw [projection,Functor.whiskerLeft_comp,← Category.assoc,Prescribed.below_classes]
  rfl

theorem lower_natural :
    (skeleton a f k).to.seq (((shapes 4).map (change a b f k f' k' g v e)).pull
      (Reduction.top 3).i) = ((shapes 3).map g).seq (skeleton b f' k').to := by
  apply NatMap.ext
  intro x s
  have m := congrArg (fun t => NatMap.app t s) (Prescribed.lower_natural a b _ v e)
  exact ((ambient a f k).map_at (ambient b f' k')
    (classesMap (Prescribed.change a b _ v e)) ((Prescribed.lower a).to.app s)).trans
      (congrArg (ambient b f' k').iso.to.app m)

theorem natural :
    Prescribed.change a b _ v e ≫ projection b f' k' =
      projection a f k ≫ transform ((shapes 4).map (change a b f k f' k' g v e)).const ∧
    Prescribed.change a b _ v e ≫ (Prescribed.P b).ambient =
      (Prescribed.P a).ambient ≫ transform v := by
  refine ⟨?_,Prescribed.ambient_natural a b _ v e⟩
  have t : (classesMap (Prescribed.change a b _ v e)).seq (ambient b f' k').iso.to =
      (ambient a f k).iso.to.seq ((shapes 4).map (change a b f k f' k' g v e)) :=
    NatMap.ext fun s => ((ambient a f k).map_at (ambient b f' k')
      (classesMap (Prescribed.change a b _ v e)) s).symm
  rw [projection,projection,← Category.assoc,Prescribed.discrete_natural,
    Category.assoc,Category.assoc]
  apply congrArg (fun m => quotient (apex a) ≫ m)
  exact congrArg (fun w => transform w.const) t

def move (e : a.thenMap (v.pull (Reduction.top 3).i) = ((shapes 3).map g).const.thenMap b)
    (p : Ends B) (c : π₀ (piece a p.pair)) :
    π₀ (piece b (p.map g).pair) :=
  cast (congrArg (fun t => π₀ (piece b t)) (p.change g).symm)
    (mapπ₀ (Prescribed.pieceMap a b _ v e p.pair) c)

theorem reroute {p q : TopPair (N (n := 3) B')} (w : p = q) (u : π₀ (piece b p)) :
    (classify b p u).val =
      (classify b q (cast (congrArg (fun t => π₀ (piece b t)) w) u)).val := by
  subst q
  rfl

theorem on_cells (p : Ends B) (u : π₀ (piece a p.pair)) :
    (Globes.cells 4 4).map (change a b f k f' k' g v e) (fibre a f k p u).val =
      (fibre b f' k' (p.map g) (move a b g v e p u)).val := by
  have eq := congrArg Subtype.val (Prescribed.classify_natural a b _ v e p.pair u)
  exact ((ambient a f k).map_eval (ambient b f' k')
    (classesMap (Prescribed.change a b _ v e)) 4 (classify a p.pair u).val).trans
    (congrArg ((ambient b f' k').eval 4) (eq.trans (reroute b (p.change g).symm _)))

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched
