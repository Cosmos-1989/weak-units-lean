module
public import WeakUnits.ElementaryWalking

@[expose] public section

/-! # The literal two-colour nerve test computes restriction of the walking mapping space -/
namespace WeakUnits.Theta.Direct
open Site Pasting
noncomputable section
variable {C : Cat} {n : Nat}
open WeakUnits.Rezk.Kan WeakUnits.Rezk.Kan.Basis
open Positive.Entire.Core (partMap restrict_iff)
open Positive.Outer.Axes (line Walking)

theorem line_eq (X : Pre (wreath C)) : horizontalSpace X = line X := rfl

def fromWalking : Transform (full isoNerve).asPre.const (Line.present CSS.walking) :=
  ⟨fun _ => ⟨fun t => t.val,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def toWalking : Transform (Line.present CSS.walking) (full isoNerve).asPre.const :=
  ⟨fun _ => ⟨fun t => ⟨t,trivial⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def walkingMaps (T : Pre (theta 1)) :
    SimpIso ((Line.present CSS.walking).maps T) ((full isoNerve).asPre.const.maps T) :=
  ⟨fromWalking.into T,toWalking.into T,fun _ => rfl,fun _ => rfl⟩

theorem walking_test (X : Pre (wreath C)) : WalkingTest X ↔ Walking X := by
  rw [WalkingTest,line_eq,exact_mapping (top start),← restrict_iff,Walking,Line.restriction]
  exact ⟨fun k => TrivialFibration.seq (walkingMaps (line X)).trivial k,
    fun k => TrivialFibration.seq (walkingMaps (line X)).symm.trivial k⟩

end
end WeakUnits.Theta.Direct
