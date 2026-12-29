module
public import WeakUnits.MixedDiagonalComparison

@[expose] public section

/-! # The composite of the individual diagonal functors is the rectangular indexing functor -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (KanObject HEquiv SimpIso)
namespace Rect.Mixed
noncomputable section
open Outer (CompleteSegal)
open Prolong (lattice row_injective Segal)
open Prolong.Full (rows Regular Layer AxisComplete)
open Prolong.Full.InnerIndex (lane laneMap rise descend along fetch supply rowIso)
variable {n r : Nat} {C D : Cat}

def index (F : Fun C D) : Index (Wide.all C) (Wide.all D) :=
  ⟨F,fun _ => trivial⟩

def keep (C : Cat) : Fun C C := (Ran.identical (Wide.all C)).toFun

def join {E : Cat} (u : Fun C D) (v : Fun D E) : Fun C E :=
  ((index u).seq (index v)).toFun

def add (F : Fun C D) : Fun (delta C) (delta D) :=
  (Prolong.Full.InnerIndex.along (index F)).toFun

def plus (M : Pre C → Prop) (Y : Pre (delta C)) : Prop :=
  Regular Y ∧ AxisComplete Y ∧ ∀ m, M (lane Y m)

/-- A typed list of changes of site. Its indices remember both sets of
fibrant objects and the composite functor on objects and morphisms. -/
inductive Route : Nat → {A B : Cat} → (Pre A → Prop) → (Pre B → Prop) → Fun A B → Type 1
  | empty {A : Cat} (M : Pre A → Prop) : Route 0 M M (keep A)
  | step {j : Nat} {A : Cat} {M : Pre A → Prop} (n r : Nat)
      {u : Fun A (shape n (r+1))} (path : Route j M (CSS n (r+1)) u) :
      Route (j+1) M (CSS (n+1) r) (join u (diagonal n r).toFun)

def Route.addOuter {M : Pre C → Prop} {N : Pre D → Prop} {F : Fun C D}
    (q : Route n M N F) : Route n (plus M) (plus N) (add F) := by
  induction q with
  | empty h => exact .empty (plus h)
  | step n r _ ih => exact .step n (r+1) ih

def route : ∀ n, Route n (CSS 0 n) (CSS n 0) (rho n).toFun
  | 0 => .empty (CSS 0 0)
  | n+1 => .step n 0 (route n).addOuter

theorem Route.local_iff {M : Pre C → Prop} {N : Pre D → Prop} {F : Fun C D}
    (q : Route n M N F) {X Y : Pre D} (p : Transform X Y) :
    Theory.Local N p ↔ Theory.Local M (p.pull F) := by
  induction q with
  | empty h => exact Iff.rfl
  | step n r _ ih => exact (detects (n := n) (r := r) p).trans (ih _)

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
