module
public import Geometry.DiagramStrictEndpoints

@[expose] public section

/-! # All three degrees of Lemma 12.1 as homotopies in the ordinary functor category -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}
namespace Families
open Theta.Positive.PureSite Theta.Positive.PureSite.Extension
open Theta.Indexed (Action Parts StrictAction Span Preserves₁ Preserves₂ Preserves₃ Sides)
open Theta.Indexed.Action (Factors)
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
variable {T : J ⥤ Pure} {Z : Source (Index J) (siteCat 4)}

abbrev AllFamilies (B : Sides (extend T)) : Prop :=
    (∀ {O : J → Type} {E : ∀ a, (objects (O a)).Ends → Type}
      {M : StrictAction (J := Index J) (fun a => free₁ (E a))}
      (P : Theta.Indexed.Span B M) (h : Preserves₁ M),
      Stable (fun a => letters₁ (E a)) h.action (raise₁ (extend T) M) (composites P)) ∧
    (∀ {O : J → Type} {E : ∀ a, (objects (O a)).Ends → Type}
      {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
      {M : StrictAction (J := Index J) (fun a => free₂ (G a))}
      (P : Theta.Indexed.Span B M) (h : Preserves₂ M),
      Stable (fun a => letters₂ (G a)) h.action (raise₂ (extend T) M) (composites P)) ∧
    (∀ {O : J → Type} {E : ∀ a, (objects (O a)).Ends → Type}
      {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
      {K : ∀ a, (free (PathCode.paths (E a)).next (G a)).Ends → Type}
      {M : StrictAction (J := Index J) (fun a => free₃ (K a))}
      (P : Theta.Indexed.Span B M) (h : Preserves₃ M),
      Stable (fun a => letters₃ (K a)) h.action (raise₃ (extend T) M) (composites P))

theorem ofNatural {B : Sides (extend T)} (w : AllNatural B) : AllFamilies B := by
  obtain ⟨a,b,d⟩ := w
  refine ⟨?_,?_,?_⟩
  · intro O E M P h
    rw [← funext (atLeg (J := J) P)]
    exact stable (J := J) _ _ _ (noFormal (J := J) M) (legEnds P) (a P h)
  · intro O E G M P h
    rw [← funext (atLeg (J := J) P)]
    exact stable (J := J) _ _ _ (noFormal (J := J) M) (legEnds P) (b P h)
  · intro O E G K M P h
    rw [← funext (atLeg (J := J) P)]
    exact stable (J := J) _ _ _ (noFormal (J := J) M) (legEnds P) (d P h)

end Families
end
end WeakUnits.Geometry.Sites.Diagrams
