module
public import WeakUnits.CompleteHoms
public import WeakUnits.MarkedLift
public import WeakUnits.PureMapping

@[expose] public section

/-! # The comparison test for a strict map into a complete target -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

open Outer (CompleteSegal)
open Disks (globes)
namespace Realization
noncomputable section
variable {X Y T : Pre (theta n)} {P Q : Space (site n)}
    {A : Marking (globes n) P} {B : Marking (globes n) Q}

/-- Equivalences for the complete Segal localization, tested by mapping spaces. -/
def Local (f : Transform X Y) : Prop :=
  ∀ T : Pre (theta n), CompleteSegal T → HEquiv (f.into T)

theorem Local.comp {f : Transform X Y} {g : Transform Y T} (e : Local f) (h : Local g) :
    Local (f.thenMap g) := fun Z k => (h Z k).comp (e Z k)

theorem Local.cancel_left {f : Transform X Y} {g : Transform Y T}
    (e : Local f) (h : Local (f.thenMap g)) :
    Local g := fun Z k => HEquiv.cancel_right (e Z k) (h Z k)

theorem Local.cancel_right {f : Transform X Y} {g : Transform Y T}
    (e : Local g) (h : Local (f.thenMap g)) :
    Local f := fun Z k => HEquiv.cancel_left (e Z k) (h Z k)

variable (A) (p : Mor P (restrict (site n) X)) (h : (A.valid X).has p.plain)

def pre (T : Pre (theta n)) :=
  (restriction (site n) X T).thenMap (p.into (restrict (site n) T))

include h in
theorem valid (r : (X.maps T).obj m) : (A.valid T).has ((pre p T).app r) := by
  let u : Arrow 0 m := Arrow.pick 0
  have l := (pre p T).natural u r
  have e : (A.valid T).has ((pre p T).app ((X.maps T).act u r)) := by
    rw [← Transform.plain_forget ((X.maps T).act u r)]
    exact ((A.post (Transform.forget ((X.maps T).act u r))).app ⟨p.plain,h⟩).property
  apply A.components _ e
  rw [l]
  exact (P.maps _).quotient.natural u _

def test (h : (A.valid X).has p.plain) (T : Pre (theta n)) :
    Map (X.maps T) (A.valid T).toSimp :=
  ⟨fun r => ⟨_,valid A p h r⟩,fun u r => Subtype.ext ((pre p T).natural u r)⟩

def Presents (h : (A.valid X).has p.plain) : Prop :=
  ∀ T : Pre (theta n), CompleteSegal T → HEquiv (test A p h T)
end
end Realization
end Positive
end WeakUnits.Theta
