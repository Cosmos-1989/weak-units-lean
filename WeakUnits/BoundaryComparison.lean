module
public import WeakUnits.GridBridge

@[expose] public section

/-! # Iterated hom fibres in Θ and the product of simplex categories -/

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

/-- The index records the remaining dimension. Each step uses a pair
of vertices of the preceding strict fibre. -/
inductive Globes (X : Pre (theta n)) : (m : Nat) → Pre (theta m) → Type 1
  | root : Globes X n X
  | step {m : Nat} {Y : Pre (theta (m+1))} (v : Globes X (m+1) Y)
      (a b : (ob (C := theta m) Y).obj 0) : Globes X m (hom (C := theta m) Y a b)

inductive Boxes (U : Pre (product n)) : (m : Nat) → Pre (product m) → Type 1
  | root : Boxes U n U
  | step {m : Nat} {V : Pre (product (m+1))} (v : Boxes U (m+1) V)
      (z : Rect.Direct.Pair (C := product m) V) :
      Boxes U m (Rect.Direct.hom (C := product m) V z)

structure Bridge (X : Pre (theta n)) (U : Pre (product n)) where
  map : Transform (multi X) U
  complete : CompleteSegal X
  folded : Fold n U
  equiv : ∀ t, HEquiv (map.val t)

def fromTheta (X : (spaces n).Obj) :
    Bridge X.val ((restrictGrid n).obj X).val where
  map := Row.replace (multi X.val)
  complete := ((models_iff _).mp X.property).1
  folded := (member.mp ((restrictGrid n).obj X).property).1
  equiv := Row.replace_equiv _

def fromGrid (U : (models n).Obj) :
    Bridge ((extendGrid n).obj U).val U.val where
  map := Multi.evaluation U.val
  complete := (member.mp U.property).1.extend
  folded := (member.mp U.property).1
  equiv := (member.mp U.property).1.counit

theorem Bridge.top (p : Bridge X U) : Multi.Top X ↔ Rect.Direct.TopDiscrete n U :=
  (Multi.top_comparison p.complete p.folded.injective p.map p.equiv).trans
    (Rect.Direct.topDiscrete_iff p.folded).symm

end Fibres
end Grid
end
end WeakUnits.Theta.Direct
