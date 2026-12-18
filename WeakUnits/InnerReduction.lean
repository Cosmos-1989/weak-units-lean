module
public import WeakUnits.OuterRecognition

@[expose] public section

/-! # Reduction of marked recognition to maps from a source row into a target row -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Row
open Rect
open Bar (Bifunctor)
open Pasting (SimpIso)
variable {A B G H : Space (inj W)} {Y T : Space (inj V)}

noncomputable section
open Unital (outer)
open Unital.Repetition (disk)
open Pasting.Degeneracy (inject)
open Disks (globes)
variable {X D T : Pre (theta (n+1))} {P : Space (site (n+1))}
    {A : Marking (globes (n+1)) P}

open Outer (ob arr one CompleteSegal)
open Pasting.ComponentsOf (Closed)
variable (A : Marking (globes (n+1)) P) (p : Mor P (restrict (site (n+1)) D))

open Realization (Local test Presents)
variable (T : Pre (theta (n+1)))

def InnerEquivalences : Prop := ∀ i j, HEquiv (inject (testRows p T i j))

def InnerTests : Prop :=
  ∀ r : (P.maps (restrict (site (n+1)) T)).obj 0, (A.valid T).has r →
    ∀ i : Nat, (testRows p T i i).saturation.has
      ((Ran.res (row (axes n) i) _ _).app ((toRect P T).app r))

theorem from_tests (h : InnerTests A p T)
    (r : (P.maps (restrict (site (n+1)) T)).obj m) (e : (A.valid T).has r) :
    (rangeTest p T).has ((toRect P T).app r) := by
  let u : Arrow 0 m := Arrow.pick 0
  have a := h _ ((A.valid T).stable u e)
  have b := (criterion (axesFull n) (cells p) (full T) _).mpr a
  rw [(toRect P T).natural] at b
  exact closed (axesFull n) (cells p) (full T) ((Simp.quotient _).natural u _) b

variable (z : Transform D X)

def label := p.seq (arrow (site (n+1)) z)

theorem test_equiv (h : (A.valid X).has (label p z).plain) (k : CompleteSegal T)
    (u : CoversUnits A p) (l : Local z) (e : InnerEquivalences p T) (w : InnerTests A p T) :
    HEquiv (test A (label p z) h T) := by
  have c : HEquiv (restrictRows (axesFull n) (cells p) (full T)) :=
    equivalence _ _ _ (fun _ => object_kan k.fibrant.injective _) e
  let g := (fromOuter D T).thenMap (restrictRows (axesFull n) (cells p) (full T))
  have r : HEquiv g := (outer_equiv k.fibrant D).comp c
  let a := (z.into T).thenMap
    (Unital.restrictMarked (outer (theta n)) (disk (theta n)) D T)
  have b : HEquiv a := (l T k).comp (Unital.Repetition.outer_unitality k D)
  exact Pasting.ComponentsOf.compare (restrictLabel p T) a _ (toRect P T) g
    (fun v => (units D).components v) (fun v => A.components v) (closed (axesFull n) (cells p) (full T)) b
    (Ran.rect_equiv _ _ k.fibrant) r
    (fun x => congrArg (fun y => Map.app y x) (square p T))
    (fun _ => rfl) (detects A p u) (from_tests A p T w)

theorem recognition (h : (A.valid X).has (label p z).plain)
    (u : CoversUnits A p) (l : Local z)
    (r : ∀ T : Pre (theta (n+1)), CompleteSegal T → InnerEquivalences p T ∧ InnerTests A p T) :
    Presents A (label p z) h :=
  fun T k => test_equiv A p T z h k u l (r T k).1 (r T k).2

end

end Row
end Positive
end WeakUnits.Theta
