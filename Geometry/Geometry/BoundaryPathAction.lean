module
public import Geometry.BoundaryStrictIso
public import Geometry.IntrinsicComponentOperations

@[expose] public section

/-! # Transport of four-cell components along a change of labelling -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched
open CategoryTheory Limits Opposite
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary
open WeakUnits.Geometry.Unital (StrictCat)
noncomputable section
variable {B : (strict 3).Obj} {T : Pre (theta 4)}
  (a b : Transform (N (n := 3) B).const (T.pull (Reduction.top 3).i))
  (f : SegalFibrant (Support.thetaSystem 4) T) (k : (topRim 3).ZeroFibres T)

open Prescribed (classify)
variable (e : Prescribed.OverLower a b) {i : Fin 4} {p q r : Ends B}

theorem over_value (x : (theta 3).Obj) (v : (N (n := 3) B).obj x) :
    e.iso.to.app (x := (Reduction.top 3).i.obj x) ((Prescribed.lower a).to.app v) =
      (Prescribed.lower b).to.app v :=
  congrArg (fun t => NatMap.app t v) e.fixes

def changePair (p : Ends B) : Prescribed.cells a p.pair ≃ Prescribed.cells b p.pair where
  toFun c := ⟨e.iso.to.app c.val,fun j =>
    (e.iso.to.natural _ _).symm.trans ((congrArg e.iso.to.app (c.property j)).trans
      (over_value a b e _ (p.pair.side j)))⟩
  invFun c := ⟨e.iso.inv.app c.val,fun j =>
    (e.iso.inv.natural _ _).symm.trans ((congrArg e.iso.inv.app
      ((c.property j).trans (over_value a b e _ (p.pair.side j)).symm)).trans
        (e.iso.left (x := (Reduction.top 3).i.obj (topGlobe 3).obj)
          ((Prescribed.lower a).to.app (p.pair.side j))))⟩
  left_inv _ := Subtype.ext (e.iso.left _)
  right_inv _ := Subtype.ext (e.iso.right _)

def along (p : Ends B) : Parts a p ≃ Parts b p :=
  (classify a p.pair).trans ((changePair a b e p).trans (classify b p.pair).symm)

theorem classify_along (p : Ends B) (c : Parts a p) :
    (classify b p.pair (along a b e p c)).val = e.iso.to.app (classify a p.pair c).val :=
  congrArg Subtype.val ((classify b p.pair).apply_symm_apply _)

theorem action (p : Ends B) (c : Parts a p) :
    (Globes.cells 4 4).map (transport a b f k e).hom (fibre a f k p c).val =
      (fibre b f k p (along a b e p c)).val :=
  ((ambient a f k).map_eval (ambient b f k) e.iso.to 4 (classify a p.pair c).val).trans
    (congrArg ((ambient b f k).eval 4) (classify_along a b e p c).symm)

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched
