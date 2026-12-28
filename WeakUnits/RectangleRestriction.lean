module
public import WeakUnits.BoundaryInclusions

@[expose] public section

/-! # Restriction to every iterated hom and lifting arbitrary pairs on the grid -/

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
variable {Y : Pre (theta m)} {V : Pre (product m)} (p : Bridge X U)

def changeIndex (U : Pre (product n)) {s t : (product n).Obj} (h : s = t) :
    Map (U.obj s) (U.obj t) := h ▸ Pasting.identity _

/-- The square compares maps in the original simplicial mapping spaces.
The ambient shape is obtained simply by prefixing a 1 at each step. -/
structure Restriction (u : Globes X m Y) where
  grid : Pre (product m)
  boxes : Boxes U m grid
  map : Bridge Y grid
  index : ∀ t, u.shape t = boxes.shape t
  square : ∀ t,
    ((u.incl t).thenMap (p.map.val (u.shape t))).thenMap (changeIndex U (index t)) =
      (map.map.val t).thenMap (boxes.incl t)

def Bridge.restrict : ∀ {m} {Y : Pre (theta m)} (u : Globes X m Y), Restriction p u
  | _, _, .root => ⟨U,.root,p,fun _ => rfl,fun _ => rfl⟩
  | _, _, .step u a b =>
    let r := Bridge.restrict u
    ⟨_,.step r.boxes (r.map.pair a b),r.map.step a b,fun t => r.index (1,t),
      fun t => Pasting.Map.ext fun x =>
        congrArg (fun f => f.app x.val) (r.square (1,t))⟩

include p in
/-- For an arbitrary prescribed grid boundary we can instead successively
lift the endpoints up to connected components and transport the maps
back to the prescribed vertices. -/
theorem Bridge.lift (v : Boxes U m V) :
    ∃ Y : Pre (theta m), Nonempty (Globes X m Y) ∧ Nonempty (Bridge Y V) := by
  induction v with
  | root => exact ⟨X,⟨.root⟩,⟨p⟩⟩
  | step v z ih =>
    obtain ⟨B,⟨u⟩,⟨q⟩⟩ := ih
    obtain ⟨a,b,r,_,_⟩ := q.reverse_step z
    exact ⟨_,⟨u.step a b⟩,⟨r⟩⟩

end Fibres
end Grid
end
end WeakUnits.Theta.Direct
