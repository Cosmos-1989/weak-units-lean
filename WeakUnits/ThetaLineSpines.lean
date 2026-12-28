module
public import WeakUnits.ThetaLineCore

@[expose] public section

/-! # Segal restrictions onto the consecutive edges are exactly the Θ₁ core tests -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section

namespace Line
open Theta (theta Pre Transform horizontal includeArrow InjectiveFibrant)
variable {m n k l : Nat} {L K M : Simp} {A B X Y : Space.{0} 1}
  {R S T : Pre (theta 1)}

open Theta.Support (thetaSystem)

open Theta.Site (top full)
open Theta.Positive.Entire.Core (partMap restrict_iff)

abbrev simplex (m : Nat) := (full (Theta.Site.yo (C := theta 1) (line m))).asPre.const
abbrev spine (m : Nat) := (core m).asPre.const

def wholeTo (m : Nat) : Transform (simplex m) (present (CSS.row m)) :=
  ⟨fun _ => ⟨fun t => Coordinates.simplex t.val.outer,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def wholeFrom (m : Nat) : Transform (present (CSS.row m)) (simplex m) :=
  ⟨fun _ => ⟨fun t => ⟨move t,trivial⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def coreTo (m : Nat) : Transform (spine m) (present (CSS.spine m).obj) :=
  ⟨fun _ => ⟨fun t => ⟨Coordinates.simplex t.val.outer,(membership t.val).mp t.property⟩,
    fun _ _ => rfl⟩,fun _ _ => rfl⟩

def coreFrom (m : Nat) : Transform (present (CSS.spine m).obj) (spine m) :=
  ⟨fun _ => ⟨fun t => ⟨move t.val,(membership (k := 0) (move t.val)).mpr t.property⟩,
    fun _ _ => rfl⟩,fun _ _ => rfl⟩

def wholeMaps (m : Nat) (S : Pre (theta 1)) :
    Pasting.SimpIso ((present (CSS.row m)).maps S) ((simplex m).maps S) :=
  ⟨(wholeTo m).into S,(wholeFrom m).into S,fun _ => rfl,fun _ => rfl⟩

def coreMaps (m : Nat) (S : Pre (theta 1)) :
    Pasting.SimpIso ((present (CSS.spine m).obj).maps S) ((spine m).maps S) :=
  ⟨(coreTo m).into S,(coreFrom m).into S,fun _ => rfl,fun _ => rfl⟩

theorem spine_iff (m : Nat) (S : Pre (theta 1)) :
    Trivial (Kan.restrict (incl (CSS.spine m)) (read S)) ↔
      TrivialFibration (Theta.Site.restrictMap S (top (core m))) := by
  refine (restriction _ _).trans (Iff.trans ?_ (restrict_iff _))
  exact ⟨fun h => TrivialFibration.seq
      (TrivialFibration.seq (wholeMaps m S).symm.trivial h) (coreMaps m S).trivial,
    fun h => TrivialFibration.seq
      (TrivialFibration.seq (wholeMaps m S).trivial h) (coreMaps m S).symm.trivial⟩

def Segal (A : Space.{0} 1) :=
  Fibrant A ∧ ∀ m, Trivial (Kan.restrict (incl (CSS.spine m)) A)

theorem segal_of (d : Theta.SegalFibrant support S) : Segal (read S) :=
  ⟨readable d.injective,fun m => (spine_iff m S).mpr (d.core (line m))⟩

end Line

end
end WeakUnits.Rezk.Kan.Basis
