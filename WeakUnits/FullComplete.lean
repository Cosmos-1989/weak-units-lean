module
public import WeakUnits.FullSegal
public import WeakUnits.FullReflection

@[expose] public section

/-! # Full unions of object components are complete and reflect all markings -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace ObjectPart
open Pasting (Sub)
open Pasting.ComponentsOf (Closed detect)
noncomputable section
variable (U : Sub (X.obj C.pt))

open Outer Boundary Pasting.Degeneracy
variable {L Z' : Simp} {X Y : Pre (theta n)}
    {B : Boundary (restrict (site n) Y) L}
    (f : Transform X Y)
    (w : ∀ x, Full (f.val x) (Y.obj x).quotient)

include w in
theorem transfer (k : CompleteFamily B) (D : Boundary (restrict (site n) X) Z') :
    Total n X D ∧ ∀ (i : Fin n) {m} (t : (X.obj ((Disks.globes n).upper i)).obj m),
      Marked X i t ↔ Marked Y i ((f.val _).app t) := by
  induction n generalizing L Z' with
  | zero => exact ⟨trivial,fun i => Fin.elim0 i⟩
  | succ n ih =>
    have v := test_components (w _) (Transport.square (C := theta n) f)
      (Transport.vertical k.good k.complete.first)
    have u := ih (X := under X) (Y := under Y) (Transport.underMap f) (fun x => w (susp x))
      k.next (suspended (W := site n) D)
    refine ⟨⟨⟨v.1,?_⟩,u.1⟩,?_⟩
    · exact fun t e => (v.2 t).mpr (k.complete.first.contains _ (Transport.invertible f _ e))
    intro i
    exact Fin.cases v.2 (fun j => u.2 j) i

theorem complete {Y : Pre (theta (n+1))} (U : Sub (Y.obj (theta (n+1)).pt))
    (h : Closed U) (k : CompleteSegal Y) : CompleteSegal (obj U) :=
  ⟨segal (S := Support.thetaSystem n) U h k.fibrant,
    (transfer (incl U) (full _ h) k.family (Boundary.closed (site (n+1)) _)).1⟩

end
end ObjectPart

end Positive
end WeakUnits.Theta
