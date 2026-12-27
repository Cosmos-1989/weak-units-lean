module
public import Geometry.ConnectedNerves
public import Geometry.ConstantNerves
public import WeakUnits.FreePresentations

@[expose] public section

/-! # Connectivity for all free terms in dimensions one to three -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (presentations)
open Cells.Plane

/-- Lemma 9.1 for the actual topological spaces prior to any replacement. -/
theorem lemma_9_1 :
    (∀ {O : Type} (E : (objects O).Ends → Type) (p : Alphabet.Word (one E)),
      ¬ (letters₁ E).generated p →
      PathConnectedSpace (space (Bar.nerve (presentations p))) ∧
      ContractibleSpace (space (Bar.nerve (presentations p)))) ∧
    (∀ {O : Type} {U : Layer (objects O).next} (G : U.Ends → Type) (p : Alphabet.Word (two G)),
      ¬ (letters₂ G).generated p → PathConnectedSpace (space (Bar.nerve (presentations p)))) ∧
    (∀ {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
      (G : V.Ends → Type) (p : Alphabet.Word (three G)),
      ¬ (letters₃ G).generated p → PathConnectedSpace (space (Bar.nerve (presentations p)))) := by
  obtain ⟨a,b,c⟩ := Cells.Native.FreeSource.lemma_9_1
  exact ⟨fun E p h => ⟨connected_nerve (a E p h).1,contracted_nerve (a E p h).2.some⟩,
    fun G p h => connected_nerve (b G p h),fun G p h => connected_nerve (c G p h)⟩

end
end WeakUnits.Geometry
