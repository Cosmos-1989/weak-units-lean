module
public import Geometry.ObstructionTest
public import Geometry.PresentationSpaces

@[expose] public section

/-! # Lemma 9.2 for the three actual free sources -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (presentations)
open Cells.Plane

open Theta Theta.Site

/-- All endpoints and all prescribed boundary paths. The dimension-two
test is on the ordinary fundamental group of the presentation space,
at any chosen vertex. In the other two dimensions extension is automatic. -/
theorem lemma_9_2 {T : Pre (theta 4)} {R : Pre (siteCat 4)} (u : Presents T R)
    (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T) :
    (∀ {O : Type} (E : (objects O).Ends → Type) (p : Alphabet.Word (one E)),
      ¬ (letters₁ E).generated p → Extension.Obstruction p (Presents.lower₁ R) 2) ∧
    (∀ {O : Type} {U : Layer (objects O).next} (G : U.Ends → Type) (p : Alphabet.Word (two G)),
      ¬ (letters₂ G).generated p → Extension.Obstruction p (Presents.lower₂ R) 1) ∧
    (∀ {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
      (G : V.Ends → Type) (p : Alphabet.Word (three G)),
      ¬ (letters₃ G).generated p → Extension.Obstruction p (Presents.lower₃ R) 0) := by
  obtain ⟨a,b,c⟩ := Cells.Native.FreeSource.lemma_9_2 u k z
  obtain ⟨d,i,j⟩ := Cells.Native.FreeSource.lemma_9_1
  exact ⟨fun E p h => Extension.upgrade (a E p h) (u.degree₁ k z).fibrant
      (d E p h).1 (fun _ => (d E p h).2),
    fun G p h => Extension.upgrade (b G p h) (u.degree₂ k z).fibrant (i G p h) (by omega),
    fun K p h => Extension.upgrade (c K p h) (u.degree₃ k z).fibrant (j K p h) (by omega)⟩

end
end WeakUnits.Geometry
