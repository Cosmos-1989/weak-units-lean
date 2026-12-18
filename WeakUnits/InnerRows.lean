module
public import WeakUnits.SegalReplacement
public import WeakUnits.RowFibrancy
public import WeakUnits.RelativeRegularity
public import WeakUnits.OccupiedSummands
public import WeakUnits.AdjoiningUnits

@[expose] public section

/-! # The row at one arrow carries the full inner diagram -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

open Unital.Extension.Pin (Inner inner family)
open Outer (CompleteSegal)
open Pasting (discrete)
open Row (level)
variable {R : Space (lattice C)} {I : Type} (B : Objects R (discrete I))

def rowAt (R : Space (lattice C)) (i : Nat) : Pre C := Entire.diagram (level R i)

def rowMap {A : Space (lattice C)} (f : Mor R A) (i : Nat) : Transform (rowAt R i) (rowAt A i) :=
  Entire.transform (f.pull (Row.row (Wide.all C) i))

def readInner (R : Space (lattice C)) : Transform (inner (extended R)) (rowAt R 1) :=
  rowMap (ε R) 1

def fillInner : Transform (rowAt R 1) (inner (extended R)) where
  val x := (overArrow B x).inv
  natural := by
    intro x y m f t
    apply (overArrow B x).one m
    exact ((overArrow B x).right _).trans (((readInner R).natural f _).trans
      (congrArg ((rowAt R 1).act f).app ((overArrow B y).right t))).symm

theorem row_injective (k : Fibrant R) (i : Nat) : InjectiveFibrant (rowAt R i) :=
  Entire.to_full (Row.Free.fibrant k i)

theorem row_replace {T : Pre (theta n)} {A : Space (lattice (theta n))}
    (g : CompleteSegal T) (p : Transform T (rowAt A a)) (h : ∀ t, HEquiv (p.val t))
    (k : Fibrant A) : CompleteSegal (rowAt A a) :=
  g.complete.replace (Boundary.good g.fibrant _) (Pasting.discrete_kan _) (row_injective k a) p h

variable {Y : Space (lattice (theta n))} (O : Objects Y (discrete I))

include O in
theorem inner_complete (g : CompleteSegal (rowAt Y 1)) : CompleteSegal (inner (extended Y)) :=
  Assembly.Sums.retract (readInner Y) (fillInner O) (fun t _ z => (overArrow O t).left z) g

theorem family_complete {P : Space (Unital.outer (theta n))} (k : Fibrant P)
    (h : CompleteSegal (inner P)) : Inner P := by
  have r := Boundary.of_projections (A := family P (site n)) h.fibrant (theta_constant n)
    (fun f t => (Ran.ground P).suspended.fixed f trivial t) (endpoint_fibration k)
  exact ⟨r,h.complete.transfer (Boundary.good h.fibrant _) r (Transform.id _) (fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩)⟩

include O in
theorem inner_replacement (k : KanRows Y) (l : CompleteSegal (rowAt Y 1)) :
    Inner (rectified Y) :=
  family_complete (fibrant _ (Ran.replaced k)) (inner_complete (replacedObjects O)
    (row_replace l (rowMap (Ran.eta Y) 1) (fun _ => Ran.unit_id Y _) (Ran.replaced k)))

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
