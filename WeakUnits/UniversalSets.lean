module
public import WeakUnits.LocalAdjunction

@[expose] public section

/-! # The universal comparison for dimension zero -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

def unrestricted (X T : Pre C) :
    Pasting.SimpIso (X.maps T) ((restrict (Wide.all C) X).maps (restrict (Wide.all C) T)) where
  to := restriction (Wide.all C) X T
  inv :=
    { app := fun r => ⟨r.val,fun f t => r.natural f trivial t⟩
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

open Outer (CompleteSegal)
open Disks (globes)
namespace Realization
noncomputable section

variable {X T : Pre (theta 0)} {P : Space (site 0)}

def unmarked (P : Space (site 0)) : Marking (globes 0) P := ⟨fun i => Fin.elim0 i⟩

theorem empty_test (A : Marking (globes 0) P) (X : Pre (theta 0))
    (p : (P.maps (restrict (site 0) X)).obj m) : (A.valid X).has p :=
  fun i => Fin.elim0 i

def allMaps (A : Marking (globes 0) P) (T : Pre (theta 0)) :
    Pasting.SimpIso (A.valid T).toSimp (P.maps (restrict (site 0) T)) :=
  ⟨(A.valid T).incl,⟨fun p => ⟨p,empty_test _ _ _⟩,fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩

theorem zero {p : Mor P (restrict (site 0) X)} (v : p.Weak)
    (A : Marking (globes 0) P) : Presents A p (empty_test A X p.plain) := by
  intro T k
  have f : Fibrant (restrict (site 0) T) := (Forms.thetaForms 0).restrict_fibrant k.fibrant.injective
  exact HEquiv.cancel_right (HEquiv.of_trivial (allMaps A T).trivial)
    ((HEquiv.of_trivial (unrestricted X T).trivial).comp (Mor.into_equiv v (Fibrant.strong f)))
end
end Realization
end Positive
end WeakUnits.Theta
