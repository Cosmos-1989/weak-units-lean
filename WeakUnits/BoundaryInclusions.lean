module
public import WeakUnits.BoundarySteps

@[expose] public section

/-! # Literal ambient inclusions of the iterated globular and grid fibres -/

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

namespace Globes
variable {Y : Pre (theta m)}

def shape {m} {Y : Pre (theta m)} (u : Globes X m Y) (t : (product m).Obj) :
    (product n).Obj :=
  match u with
  | .root => t
  | .step s _ _ => s.shape (1,t)

def incl : ∀ {m} {Y : Pre (theta m)} (u : Globes X m Y) (t : (product m).Obj),
    Map ((multi Y).obj t) ((multi X).obj (u.shape t))
  | _, _, .root, _ => Pasting.identity _
  | _, _, .step s _ _, t => ⟨fun v => (s.incl (1,t)).app v.val,
      fun f v => (s.incl (1,t)).natural f v.val⟩

theorem mono (u : Globes X m Y) (t : (product m).Obj) :
    Function.Injective ((u.incl t).app (m := k)) := by
  induction u with
  | root => exact fun _ _ e => e
  | step _ _ _ ih =>
    exact fun _ _ e => Subtype.ext (ih (1,t) e)
end Globes

namespace Boxes
variable {V : Pre (product m)}

def shape {m} {V : Pre (product m)} (u : Boxes U m V) (t : (product m).Obj) :
    (product n).Obj :=
  match u with
  | .root => t
  | .step s _ => s.shape (1,t)

def incl : ∀ {m} {V : Pre (product m)} (u : Boxes U m V) (t : (product m).Obj),
    Map (V.obj t) (U.obj (u.shape t))
  | _, _, .root, _ => Pasting.identity _
  | _, _, .step s _, t => ⟨fun v => (s.incl (1,t)).app v.val,
      fun f v => (s.incl (1,t)).natural f v.val⟩

theorem mono (u : Boxes U m V) (t : (product m).Obj) :
    Function.Injective ((u.incl t).app (m := k)) := by
  induction u with
  | root => exact fun _ _ e => e
  | step _ _ ih =>
    exact fun _ _ e => Subtype.ext (ih (1,t) e)
end Boxes

end Fibres
end Grid
end
end WeakUnits.Theta.Direct
