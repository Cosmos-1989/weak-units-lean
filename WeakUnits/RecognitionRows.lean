module
public import WeakUnits.OuterDensity
public import WeakUnits.PaddedEquivalence
public import WeakUnits.LocalTests
public import WeakUnits.ComponentComparison

@[expose] public section

/-! # The strict comparison square after change of objects and outer unital restriction -/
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

def inside (W : Wide C) : Index W.step (outer C) :=
  ⟨⟨id,fun f => f,fun _ => rfl,fun _ _ => rfl⟩,fun h => ⟨h.1,fun _ _ _ => trivial⟩⟩

abbrev axesFull (n : Nat) := (rho n).seq (Unital.embed (site n))
abbrev full (D : Pre (theta (n+1))) := rows (Wide.all (theta n)) D
abbrev rect (P : Space (site (n+1))) := P.pull (rho (n+1))

variable (p : Mor P (restrict (site (n+1)) D)) (T : Pre (theta (n+1)))

def restrictLabel :
    Map ((restrict (outer (theta n)) D).maps (restrict (outer (theta n)) T))
      (P.maps (restrict (site (n+1)) T)) :=
  (Ran.pullMap (inside (site n)) _ _).thenMap (p.into _)

def cells : Mor (rect P) ((full D).pull (expand (axesFull n))) := p.pull (rho (n+1))

def testRows (i j : Nat) := piece (axesFull n) (cells p) (full T) i j
def rangeTest := allowed (axesFull n) (cells p) (full T)

def toRect (P : Space (site (n+1))) (T : Pre (theta (n+1))) :=
  Ran.coherent (rho (n+1)) P (restrict (site (n+1)) T)

theorem square :
    (restrictLabel p T).thenMap (toRect P T) =
      (fromOuter D T).thenMap (change (axesFull n) (cells p) (full T)) := by
  apply Pasting.Map.ext
  intro m r
  apply Ran.by_eval
  intro k q u v
  refine (Ran.eval_strict (rho (n+1)) _ q u v).trans ?_
  let a := ((cells p).val q.last).app v
  exact ((Ran.eval_res (expand (axesFull n)) ((fromOuter D T).app r) q u a).trans
    (Ran.eval_strict (boxes (Wide.all (theta n))) r
      (q.post (Ran.parameters (expand (axesFull n)))) u a)).symm

end

end Row
end Positive
end WeakUnits.Theta
