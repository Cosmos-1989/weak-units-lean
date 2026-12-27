module
public import Geometry.TheoremEleven

@[expose] public section

/-! # Geometric lifting of natural paths for generator-preserving diagrams -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive Theta.Positive.PureSite Theta.Indexed
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource
open Cells.Plane Cells.Plane.Comparison
open RelativePaths (ClosedFamilies StableFamilies)

open Cells.Algebraic
variable {J : Ordinary.Category.{0,0}} {R : Theta.Indexed.Target (opposite J) (siteCat 4)}

abbrev NaturalFamilies (B : Sides R) : Prop :=
    (∀ {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
      {M : StrictAction (J := opposite J) (fun a => free₁ (E a))} (P : Theta.Indexed.Span B M)
      (h : Preserves₁ M),
      StableFamilies (J := opposite J) (fun a => letters₁ (E a)) h.action (Z := R.at₁) P.ends₁) ∧
    (∀ {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
      {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
      {M : StrictAction (J := opposite J) (fun a => free₂ (G a))} (P : Theta.Indexed.Span B M)
      (h : Preserves₂ M),
      StableFamilies (J := opposite J) (fun a => letters₂ (G a)) h.action (Z := R.at₂) P.ends₂) ∧
    (∀ {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
      {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
      {K : ∀ a, (free (PathCode.paths (E a)).next (G a)).Ends → Type}
      {M : StrictAction (J := opposite J) (fun a => free₃ (K a))} (P : Theta.Indexed.Span B M)
      (h : Preserves₃ M),
      StableFamilies (J := opposite J) (fun a => letters₃ (K a)) h.action (Z := R.at₃) P.ends₃)

theorem realize_natural {B : Sides R} (w : NaturalPaths B) : NaturalFamilies B := by
  obtain ⟨a,d,e⟩ := w
  exact ⟨fun P h => RelativePaths.stable _ _ _ (a P h),
    fun P h => RelativePaths.stable _ _ _ (d P h),
    fun P h => RelativePaths.stable _ _ _ (e P h)⟩

/-- The restriction is on the space of natural transformations of the
entire diagram. The lifting applies also to any stable subfamily. -/
theorem lemma_12_1 (B : Sides R) (i : Theta.Indexed.Injective R) (p : PresentsEach R)
    (c : ∀ j a, ComponentComparison ((B.labelled j).mark a)) : NaturalFamilies B :=
  realize_natural (Cells.Algebraic.lemma_12_1 B i p c)

theorem natural_on_rectangles (P : PresentedArrows R) (i : Theta.Indexed.Injective R) (B : Sides R)
    (c : ∀ j a, PureRows.Comparison (P.present a) ((B.labelled j).mark a)) : NaturalFamilies B :=
  realize_natural (PureRows.diagram_comparisons P i B c).1

end
end WeakUnits.Geometry
