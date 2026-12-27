module
public import Geometry.DiagramsOfModels
public import WeakUnits.AmbientTheta

@[expose] public section

/-! # Enriched and unenriched tests for the full subcategory of truncated complete models -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
variable {n : ℕ} {A B D T : Full (theta n)}

namespace Reflection
open Theta.Positive

abbrev start (i : Models.Index n) := simplicial (Models.tests n i).src
abbrev finish (i : Models.Index n) := simplicial (Models.tests n i).dst

def test (i : Models.Index n) : start i ⟶ finish i := transform (Models.tests n i).inc

theorem test_mono (i : Models.Index n) : Mono (test i) :=
  (mono_iff _).mpr (Models.tests n i).mono

theorem model_iff (A : Full (theta n)) : spaces n A ↔ Models.Model (read A) :=
  (theta_description n).objects A

theorem enriched (A : Full (theta n)) :
    spaces n A ↔ Fibrant A ∧ ∀ i : Models.Index n, Small.Trivial (pre (test i) A) := by
  rw [model_iff,Models.enriched,fibrant_iff]
  exact and_congr_right fun _ => forall_congr' fun i => (Small.trivial_iff (pre (test i) A)).symm

theorem extensions (A : Full (theta n)) :
    spaces n A ↔ Fibrant A ∧ ∀ (i : Models.Index n) (f : start i ⟶ A),
      ∃ g : finish i ⟶ A, test i ≫ g = f := by
  rw [model_iff,Models.extensions,fibrant_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h i f
    obtain ⟨g,e⟩ := h i (readMap f)
    exact ⟨maps _ _ g,read_injective e⟩
  intro h i f
  obtain ⟨g,e⟩ := h i (maps (start i) A f)
  exact ⟨readMap g,congrArg readMap e⟩

/-- The extra generators are precisely the pushout products with
boundaries of dimension at least two. -/
theorem top_tests (h : Fibrant A) :
    Truncated A ↔ ∀ m : ℕ, Small.Trivial (pre (test (n := n) (.inr m)) A) := by
  rw [truncated_iff]
  have k : InjectiveFibrant (read A) := (fibrant_iff _).mp h
  refine ⟨fun t m => (Small.trivial_iff _).mpr (TopTests.top_valid k t m),fun p => ?_⟩
  apply TopTests.top_criterion k
  intro m f
  have t : Pasting.TrivialFibration ((TopTests.generator n m).inc.into (read A)) :=
    (Small.trivial_iff _).mp (p m)
  obtain ⟨s⟩ := Pasting.TrivialFibration.contracts t
  exact ⟨Transform.forget (s.sectionMap.app f.plain),congrArg Transform.forget (s.right f.plain)⟩

end Reflection
end
end WeakUnits.Geometry.Sites
