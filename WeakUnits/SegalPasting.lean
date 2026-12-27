module
public import WeakUnits.LocalizedDetection
public import WeakUnits.NervePushout
public import WeakUnits.CompletedEquivalence

@[expose] public section

/-! # Pasting after Segalification and complete Segal replacement -/

namespace WeakUnits.Theta
open Site Positive Positive.Entire
open Pasting (SimpIso Map HEquiv TrivialFibration Contraction)
noncomputable section
variable {C : Cat} {S : Support C} {X Y T : Pre C}

namespace Positive.Entire.Segal

/-- Testing the genuine comparison map on simplicial presheaves. -/
theorem detects (S : Support C) (f : Transform X Y) :
    (∀ T, SegalFibrant S T → HEquiv (f.into T)) ↔
      ∀ x, HEquiv ((map S f).val x) := by
  rw [← Localization.Inverts.detects (cores S) f]
  exact ⟨fun a T k => a T ((local_iff _ _).mp k),fun a T k => a T ((local_iff _ _).mpr k)⟩

def onFull (P : SetPre C) (T : Pre C) :
    SimpIso (P.const.maps T) ((full P).asPre.const.maps T) where
  to := (full P).embed.const.into T
  inv := (show NatMap P (full P).asPre from ⟨fun s => ⟨s,trivial⟩,fun _ _ => rfl⟩).const.into T
  left _ := rfl
  right _ := rfl

theorem on_part {P : SetPre C} (A : Part P) (T : Pre C) :
    TrivialFibration (A.embed.const.into T) ↔ TrivialFibration (restrictMap T (top A)) := by
  rw [← Core.restrict_iff]
  exact ⟨fun h => TrivialFibration.seq (onFull P T).symm.trivial h,
    fun h => TrivialFibration.seq (onFull P T).trivial h⟩

end Positive.Entire.Segal

namespace NerveStep
variable {n : Nat} {L H : SetPre (theta n)} {I : Type} {z : (theta n).Obj}
    (s : NerveStep L H I z)

theorem mapping {U : Pre (theta n)} (k : SegalFibrant (Support.thetaSystem n) U) :
    TrivialFibration (s.comparison.const.into U) :=
  (Entire.Segal.on_part _ _).mpr ((s.strong.2 k).1)

theorem reflected :
    ∀ x, HEquiv ((Entire.Segal.map (Support.thetaSystem n) s.comparison.const).val x) :=
  (Entire.Segal.detects _ _).mp fun _ k => HEquiv.of_trivial (s.mapping k)

theorem completed :
    Realization.Pointwise (Realization.Completion.map s.comparison.const) :=
  (Realization.Completion.detects _).mp
    (fun _ k => HEquiv.of_trivial (s.mapping k.fibrant))

end NerveStep

end
end WeakUnits.Theta
