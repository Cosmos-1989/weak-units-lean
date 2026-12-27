module
public import Geometry.PresheafFamilies
public import WeakUnits.CompletionGenerators
public import WeakUnits.TruncatedLayers

@[expose] public section

/-! # Complete Segal diagrams on Θₙ characterized by simplicial mapping spaces -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site

namespace Sites
variable {C D : Theta.Cat} {X Y Z : Pre C}

variable {F G H : Full C}

open Positive.Outer (CompleteSegal)
open Positive.Realization
open Positive.Rect.Multi (Top truncated)
variable {n : ℕ} {A B : Full (theta n)}

abbrev source (i : Completion.Keys n) := simplicial (Completion.tests n i).src
abbrev destination (i : Completion.Keys n) := simplicial (Completion.tests n i).dst

def generator (i : Completion.Keys n) : source i ⟶ destination i :=
  transform (Completion.tests n i).inc

theorem generator_mono (i : Completion.Keys n) : Mono (generator i) :=
  (mono_iff _).mpr (Completion.tests n i).mono

/-- The tests are core inclusions, saturation of degeneracies on the
globes and the tests with witnesses for left and right inverse triangles. -/
def Complete (A : Full (theta n)) : Prop :=
  Fibrant A ∧ ∀ i : Completion.Keys n, Small.Trivial (pre (generator i) A)

theorem complete_iff (A : Full (theta n)) : Complete A ↔ CompleteSegal (read A) := by
  constructor
  · rintro ⟨k,h⟩
    apply Completion.criterion ((fibrant_iff _).mp k)
    intro i f
    have t : Pasting.TrivialFibration ((Completion.tests n i).inc.into (read A)) :=
      (Small.trivial_iff _).mp (h i)
    obtain ⟨s⟩ := Pasting.TrivialFibration.contracts t
    exact ⟨Transform.forget (s.sectionMap.app f.plain),congrArg Transform.forget (s.right f.plain)⟩
  intro h
  exact ⟨(fibrant_iff _).mpr h.fibrant.injective,fun i =>
    (Small.trivial_iff _).mpr (Completion.valid h i)⟩

theorem complete_extensions (A : Full (theta n)) :
    Complete A ↔ Fibrant A ∧ ∀ (i : Completion.Keys n) (f : source i ⟶ A),
      ∃ g : destination i ⟶ A, generator i ≫ g = f := by
  rw [complete_iff,Completion.characterization,fibrant_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h i f
    obtain ⟨g,e⟩ := h i (readMap f)
    exact ⟨maps _ _ g,read_injective e⟩
  intro h i f
  obtain ⟨g,e⟩ := h i (maps (source i) A f)
  exact ⟨readMap g,congrArg readMap e⟩

theorem Complete.values (h : Complete A) (i) : SSet.KanComplex (A.obj i) := Fibrant.values h.1 i

theorem Complete.mapping (h : Complete A) (B : Full (theta n)) :
    SSet.KanComplex (Mapping B A) := Fibrant.mapping h.1 B

end Sites

end
end WeakUnits.Geometry
