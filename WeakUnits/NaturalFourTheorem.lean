module
public import WeakUnits.NaturalFullHeights

@[expose] public section

/-! # Lemma 12.1 for source diagrams on the four-dimensional site -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Ordinary Indexed
noncomputable section
open Site.PathRestriction (Solves)
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open Cells.Native.FreeSource Cells.Plane Cells.Plane.Comparison
variable {J : Category.{0,0}} {R : Indexed.Target J (siteCat 4)} {B : Sides R}
    {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
    {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
    {K : ∀ a, (free (PathCode.paths (E a)).next (G a)).Ends → Type}

abbrev AllNatural (B : Sides R) : Prop :=
    (∀ {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
      {M : StrictAction (J := J) (fun a => free₁ (E a))}
      (P : Indexed.Span B M) (h : Preserves₁ M),
      Natural (fun a => letters₁ (E a)) h.action (raise₁ R M) (legEnds P)) ∧
    (∀ {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
      {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
      {M : StrictAction (J := J) (fun a => free₂ (G a))}
      (P : Indexed.Span B M) (h : Preserves₂ M),
      Natural (fun a => letters₂ (G a)) h.action (raise₂ R M) (legEnds P)) ∧
    (∀ {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
      {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
      {K : ∀ a, (free (PathCode.paths (E a)).next (G a)).Ends → Type}
      {M : StrictAction (J := J) (fun a => free₃ (K a))}
      (P : Indexed.Span B M) (h : Preserves₃ M),
      Natural (fun a => letters₃ (K a)) h.action (raise₃ R M) (legEnds P))

/-- The indexing category acts contravariantly. For a covariant diagram
take its opposite. The presented arrow lifts enter the strict comparison
of diagrams, but are unnecessary for this path extension assertion. -/
theorem lemma_12_1 (B : Sides R) {X : J.Obj → Pre (theta 4)}
    (p : ∀ a, Presents (X a) (R.obj a)) (k : ∀ a, Outer.CompleteSegal (X a))
    (z : ∀ a, Rect.Multi.Top (X a)) (i : Indexed.Injective R)
    (c : ∀ j a, PureRows.Comparison (p a) ((B.labelled j).mark a)) : AllNatural B :=
  ⟨fun P h => natural₁ B p k z i c P h,fun P h => natural₂ B p k z i c P h,
    fun P h => natural₃ B p k z i c P h⟩

end
end WeakUnits.Theta.Positive.PureSite.Extension
