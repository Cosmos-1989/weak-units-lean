module
public import WeakUnits.ClassRecognition
public import WeakUnits.GlobeCollapses

@[expose] public section

/-! # Rezk completeness in the successive arrow families and all globe tests -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

theorem regular {S : Support C} (g : A.Good S.wreathSystem) (c : Complete A) :
    Regular A := ⟨g.spinal _,g.kan _,g.endpoints _,c⟩

def Total : ∀ (n : Nat) (X : Pre (theta n)) {Z : Simp},
    Boundary (restrict (site n) X) Z → Prop
  | 0, _, _, _ => True
  | n+1, X, _, A => Complete (X := X) (W := site n) A ∧
      Total n (under X) (suspended (W := site n) A)

theorem Total.first {T : Pre (theta (n+1))} {A : Boundary (restrict (site (n+1)) T) Z}
    (c : Total (n+1) T A) : Complete (W := site n) (X := T) A := c.1

theorem Total.next {T : Pre (theta (n+1))} {A : Boundary (restrict (site (n+1)) T) Z}
    (c : Total (n+1) T A) : Total n (under T) (suspended (W := site n) A) := c.2

theorem Total.globes {T : Pre (theta n)} {A : Boundary (restrict (site n) T) Z}
    (c : Total n T A) : Disks.Complete T := by
  induction n generalizing Z with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i
    exact Fin.cases c.first.test (fun j => ih c.next j) i

def Rezk (T : Pre (theta n)) : Prop := Total n T (closed (site n) T)

theorem Rezk.tests {T : Pre (theta n)} (c : Rezk T) : Disks.Complete T :=
  Total.globes c
end
end Outer

end Positive
end WeakUnits.Theta
