module
public import WeakUnits.IteratedSquares

@[expose] public section

/-! # The map on nested grid fibres is the actual ambient grid map -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
namespace Grid
open Rect.Multi (truncated model)
open Rect.Direct (models)
open Tamsamani.Recursive.Essential (tupleSets tuples_iff)
namespace Fibres
open Outer (CompleteSegal ob)
open Outer.Action (hom)
open Multi (Fold)
open Pasting (Simp Map)
variable {n m k : Nat}
  {X : Pre (theta n)} {U : Pre (product n)}
variable {Y : Pre (theta n)} {V : Pre (product n)}
  {p : Bridge X U} {q : Bridge Y V}
namespace Square
variable (s : Square p q)

variable {A : Pre (theta m)} (u : Globes X m A)

theorem gridIndex (t : (product m).Obj) :
    (p.restrict u).boxes.shape t = (q.restrict (s.descend u).bound).boxes.shape t :=
  ((p.restrict u).index t).symm.trans (((s.descend u).index t).trans
    ((q.restrict (s.descend u).bound).index t))

theorem inherited_right (t : (product m).Obj) :
    (((p.restrict u).boxes.incl t).thenMap
      (s.right.val ((p.restrict u).boxes.shape t))).thenMap (changeIndex V (s.gridIndex u t)) =
      ((s.descend u).square.right.val t).thenMap
        ((q.restrict (s.descend u).bound).boxes.incl t) := by
  induction u with
  | root => rfl
  | step u a b ih =>
    let r := s.descend u
    apply Map.ext
    intro n x
    have h := along_val r.square.right (r.square.pairs a b) t x
    exact (congrArg (fun g => g.app x.val) (ih (1,t))).trans
      (congrArg ((q.restrict r.bound).boxes.incl (1,t)).app h.symm)

theorem detects_all :
    (∀ u : Globes X m A, ∀ t, HEquiv ((s.descend u).square.right.val t)) ↔
    ∀ u : Globes X m A, ∀ t, HEquiv ((s.descend u).square.left.val ((rho m).obj t)) :=
  forall_congr' fun u => forall_congr' (s.compare_at u)

end Square
end Fibres
end Grid
end
end WeakUnits.Theta.Direct
