module
public import WeakUnits.RectangleHomSquare

@[expose] public section

/-! # One commutative square for each prescribed iterated hom fibre -/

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

structure Descent {A : Pre (theta m)} (u : Globes X m A) where
  target : Pre (theta m)
  bound : Globes Y m target
  square : Square (p.restrict u).map (q.restrict bound).map
  index : ∀ t, u.shape t = bound.shape t
  inherited : ∀ t,
    ((u.incl t).thenMap ((s.left.pull (rho n).toFun).val (u.shape t))).thenMap
      (changeIndex (multi Y) (index t)) =
      ((square.left.pull (rho m).toFun).val t).thenMap (bound.incl t)

def descend : ∀ {m} {A : Pre (theta m)} (u : Globes X m A), Descent s u
  | _, _, .root => ⟨Y,.root,s,fun _ => rfl,fun _ => rfl⟩
  | _, _, .step u a b =>
    let r := descend u
    ⟨_,.step r.bound (Outer.DK.sends r.square.left a) (Outer.DK.sends r.square.left b),
      r.square.step a b,fun t => r.index (1,t),
      fun t => Map.ext fun x => congrArg (fun f => f.app x.val) (r.inherited (1,t))⟩

variable {A : Pre (theta m)} (u : Globes X m A)

theorem compare_at (t : (product m).Obj) :
    HEquiv ((s.descend u).square.right.val t) ↔
    HEquiv ((s.descend u).square.left.val ((rho m).obj t)) :=
  (s.descend u).square.detects t

theorem preserves_at (w : Realization.Pointwise s.left) :
    Realization.Pointwise (s.descend u).square.left ∧
    ∀ t, HEquiv ((s.descend u).square.right.val t) := by
  suffices h : Realization.Pointwise (s.descend u).square.left from
    ⟨h,fun t => (s.compare_at u t).mpr (h _)⟩
  induction u with
  | root => exact w
  | step u a b ih =>
    let r := s.descend u
    exact ((Outer.DK.criterion r.square.left (p.restrict u).map.complete
      (q.restrict r.bound).map.complete).mp ih).2 a b

end Square
end Fibres
end Grid
end
end WeakUnits.Theta.Direct
