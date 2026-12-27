module
public import WeakUnits.FourTowerEquivalence

@[expose] public section

/-! # Every four-dimensional tower has a unique presentation by four explicit layers -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf ClassOf atoms down Correct Related)
open Labels.Arrays (UnitMarking Admits point_marks)
open Disks (globes)
variable {U V W : Four.{0}}

theorem initial_ext {n} {A B : Layer (initial n)} (e : A.X = B.X) : A = B := by
  cases A
  cases B
  dsimp only at e
  cases e
  rw [Layer.mk.injEq]
  refine ⟨rfl,heq_of_eq ?_⟩
  funext i a b c p
  exact False.elim p

theorem initial_eq {n} (A : Layer (initial n)) : A = objects (A.X .unit) n :=
  initial_ext rfl

theorem tower_onto : Function.Surjective tower := by
  intro Q
  cases Q with
  | step _ A T =>
    obtain ⟨O,rfl⟩ : ∃ O, A = objects O := ⟨_,initial_eq A⟩
    cases T with
    | step _ A T =>
      cases T with
      | step _ B T =>
        cases T with
        | step _ C T =>
          cases T with
          | last D => exact ⟨⟨O,A,B,C,D⟩,rfl⟩

theorem tower_injective : Function.Injective tower := by
  rintro ⟨O,A,B,C,D⟩ ⟨P,E,F,G,H⟩ e
  have h : O = P := congrArg (fun t : Globular 4 => t.layer.X .unit) e
  cases h
  unfold tower stage₁ stage₂ stage₃ stage₄ at e
  cases e
  rfl

end
end WeakUnits.Cells.Native.FourNerve
