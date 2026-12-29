module
public import Geometry.YonedaBinaryIntersection

@[expose] public section

/-! # Lemma 12.2 for the union on an arbitrary or chosen Mathlib pushout -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Limits Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Positive
namespace Gluing
variable {C : Theta.Cat} {W : Wide C}

open Theta.Collapse PureSite
variable {n : ℕ}

variable {i : Fin n} {X Y : Pos (arrows n)} {a b : summit n ⟶ X}

theorem lemma_12_2 (h : IsPushout (leg i true) (leg i false) a b) :
    Mono (Inert.actualInclusion (region a b)) ∧
      ∀ F : PositiveDiagram (arrows n), Right.pureSegal F →
        Inert.Local (Inert.actualInclusion (region a b)) ((Inert.resolve _).obj F) := by
  rw [region_eq h]
  refine ⟨Inert.inclusion_mono _,fun F s => ?_⟩
  exact local_at_pushout h _ (Inert.resolved F) ((Inert.resolved_test F).mp s)

theorem exists_pushout (i : Fin n) : HasPushout (leg i true) (leg i false) :=
  (pure_square i).toIsPushout.hasPushout

section
variable (i : Fin n)
local instance choice : HasPushout (leg i true) (leg i false) := exists_pushout i

abbrev chosen := pushout (leg i true) (leg i false)
abbrev first : summit n ⟶ chosen i := pushout.inl _ _
abbrev second : summit n ⟶ chosen i := pushout.inr _ _

theorem chosen_lemma (F : PositiveDiagram (arrows n)) (h : Inert.Injective F)
    (s : Right.pureSegal F) :
    Inert.Local (Inert.actualInclusion (region (first i) (second i))) F := by
  have t : IsPushout (leg i true) (leg i false) (first i) (second i) :=
    IsPushout.of_hasPushout _ _
  rw [region_eq t]
  intro K L j m
  exact local_at_pushout t F h s j

end

end Gluing
end
end WeakUnits.Geometry.Sites
