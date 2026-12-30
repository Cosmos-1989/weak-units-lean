module
public import Geometry.LocalExtensionTheorem
public import Geometry.FreeLiftObstruction

@[expose] public section

/-! # Lemma 9.2 in dimensions one to three on the actual ordinary colimits -/
namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (presentations)
open Cells.Plane

open Theta Theta.Site

theorem ordinary_lemma_9_2 {T : Pre (theta 4)} {R : Pre (siteCat 4)} (u : Presents T R)
    (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T) :
    (∀ {O : Type} (E : (objects O).Ends → Type) (p : Alphabet.Word (one E)),
      ¬ (letters₁ E).generated p → LocalExtension.ObstructionOnPair p (Presents.lower₁ R) 2) ∧
    (∀ {O : Type} {U : Layer (objects O).next} (G : U.Ends → Type) (p : Alphabet.Word (two G)),
      ¬ (letters₂ G).generated p → LocalExtension.ObstructionOnPair p (Presents.lower₂ R) 1) ∧
    (∀ {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
      (G : V.Ends → Type) (p : Alphabet.Word (three G)),
      ¬ (letters₃ G).generated p → LocalExtension.ObstructionOnPair p (Presents.lower₃ R) 0) := by
  obtain ⟨a,b,c⟩ := FreeSource.colimit_lemma_9_2 u k z
  exact ⟨fun E p h => LocalExtension.upgrade (a E p h) (u.degree₁ k z).fibrant,
    fun G p h => LocalExtension.upgrade (b G p h) (u.degree₂ k z).fibrant,
    fun K p h => LocalExtension.upgrade (c K p h) (u.degree₃ k z).fibrant⟩

end
end WeakUnits.Geometry
