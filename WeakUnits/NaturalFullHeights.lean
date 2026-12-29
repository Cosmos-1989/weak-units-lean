module
public import WeakUnits.NaturalClosedImages
public import WeakUnits.FreeDiagramHeight
public import WeakUnits.SpanningEndpoints

@[expose] public section

/-! # Natural extensions on the full site starting only from objectwise presentations -/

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
variable (B : Sides R) {X : J.Obj → Pre (theta 4)}
    (p : ∀ a, Presents (X a) (R.obj a)) (k : ∀ a, Outer.CompleteSegal (X a))
    (z : ∀ a, Rect.Multi.Top (X a)) (i : Indexed.Injective R)
    (c : ∀ j a, PureRows.Comparison (p a) ((B.labelled j).mark a))
include k z i c

theorem natural₁ {M : StrictAction (J := J) (fun a => free₁ (E a))}
    (P : Indexed.Span B M) (h : Preserves₁ M) :
    Natural (fun a => letters₁ (E a)) h.action (raise₁ R M) (legEnds P) := by
  obtain ⟨s⟩ := Indexed.Target.splits i
  apply assemble _ _ _ _ s (fun a => (p a).fibrant)
  intro a b f
  erw [funext (on_arrow P f)]
  have u := Extension.theorem_11_2 (A := fun j => B.obj j a) (fun j => (B.labelled j).mark a)
    (p a) (k a) (z a) (fun j => c j a)
  exact (u.1 (throughLeg P f)).images

theorem natural₂ {M : StrictAction (J := J) (fun a => free₂ (G a))}
    (P : Indexed.Span B M) (h : Preserves₂ M) :
    Natural (fun a => letters₂ (G a)) h.action (raise₂ R M) (legEnds P) := by
  obtain ⟨s⟩ := Indexed.Target.splits i
  apply assemble _ _ _ _ s (fun a => (p a).fibrant)
  intro a b f
  erw [funext (on_arrow P f)]
  have u := Extension.theorem_11_2 (A := fun j => B.obj j a) (fun j => (B.labelled j).mark a)
    (p a) (k a) (z a) (fun j => c j a)
  exact (u.2.1 (throughLeg P f)).images

theorem natural₃ {M : StrictAction (J := J) (fun a => free₃ (K a))}
    (P : Indexed.Span B M) (h : Preserves₃ M) :
    Natural (fun a => letters₃ (K a)) h.action (raise₃ R M) (legEnds P) := by
  obtain ⟨s⟩ := Indexed.Target.splits i
  apply assemble _ _ _ _ s (fun a => (p a).fibrant)
  intro a b f
  erw [funext (on_arrow P f)]
  have u := Extension.theorem_11_2 (A := fun j => B.obj j a) (fun j => (B.labelled j).mark a)
    (p a) (k a) (z a) (fun j => c j a)
  exact (u.2.2 (throughLeg P f)).images

end
end WeakUnits.Theta.Positive.PureSite.Extension
