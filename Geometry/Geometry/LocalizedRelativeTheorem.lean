module
public import Geometry.PureAmbientExtension

@[expose] public section

/-! # Theorem 11.2 from an isomorphism in any ambient localization -/
namespace WeakUnits.Geometry.Sites.Prescribed.Universal
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagrams (Pure ObjectPresentation restrictFull)
open Theta.Indexed Theta.Indexed.Computads
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open WeakUnits.Geometry.Localization Rezk.Kan Joyal.Marked
noncomputable section
variable {n : ℕ} {Z : Pure}
    {K : SSet.{1}} {j : original (PureAmbient.diagrams (PureSite.arrows 4)) ⟶ K}
open Adjoin CellLevel
variable {A : Fin 2 → Four.{0}}
/-- Starting with only essential image membership, the component
criteria suffice for every free source over the given common target. -/
theorem comparison_from_image (m : IsLocalization (marked _) j)
    (h : Inert.Injective Z) (d : PureAmbient.PresentedAt j Z)
    (p : ∀ i, plain (A i) ⟶ Z) (c : ∀ i, ComponentComparison (label (p i))) :
    OnFree p := by
  obtain ⟨u⟩ := (PureAmbient.presented_iff m h).mp d
  obtain ⟨s,f,v⟩ := Computads.theorem_11_2 (C := A) (fun i => label (p i))
    (presentation h u) ((complete_iff _).mp u.complete) ((truncated_iff _).mp u.top)
    (fun i => (test h u _).mpr (c i))
  exact ⟨fun E a => of_pair _ _ p a (s E a),
    fun E F a => of_pair _ _ p a (f E F a),
    fun E F G a => of_pair _ _ p a (v E F G a)⟩

theorem simultaneous (m : IsLocalization (marked _) j)
    (h : Inert.Injective Z) (d : PureAmbient.PresentedAt j Z) :
    FreeTowers.WithMaps (extend Z) ∧
    ∀ {A : Fin 2 → Four.{0}} (p : ∀ i, plain (A i) ⟶ Z),
      (∀ i, ComponentComparison (label (p i))) → OnFree p :=
  ⟨lemma_9_2 m h d,fun p c => comparison_from_image m h d p c⟩

end
end WeakUnits.Geometry.Sites.Prescribed.Universal
