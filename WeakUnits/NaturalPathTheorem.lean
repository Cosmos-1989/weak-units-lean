module
public import WeakUnits.NaturalPathFamilies
public import WeakUnits.CellwiseSpan

@[expose] public section

/-! # Natural paths over free diagrams in all three dimensions -/

namespace WeakUnits.Cells.Algebraic
open Ordinary (Category Relative RelFun)
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Indexed
open Rewriting.Construction.Tower.Replacement (withHoms)
noncomputable section
variable {J : Category.{0,0}} {R : Target (opposite J) (siteCat 4)}

open Native Native.FreeSource Native.Levels Plane

abbrev NaturalPaths (B : Sides R) : Prop :=
    (∀ {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
      {M : StrictAction (J := opposite J) (fun a => free₁ (E a))} (P : Indexed.Span B M)
      (h : Preserves₁ M),
      Action.Comparison (J := opposite J) (fun a => letters₁ (E a)) h.action (Z := R.at₁) P.ends₁) ∧
    (∀ {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
      {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
      {M : StrictAction (J := opposite J) (fun a => free₂ (G a))} (P : Indexed.Span B M)
      (h : Preserves₂ M),
      Action.Comparison (J := opposite J) (fun a => letters₂ (G a)) h.action (Z := R.at₂) P.ends₂) ∧
    (∀ {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
      {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
      {K : ∀ a, (free (PathCode.paths (E a)).next (G a)).Ends → Type}
      {M : StrictAction (J := opposite J) (fun a => free₃ (K a))} (P : Indexed.Span B M)
      (h : Preserves₃ M),
      Action.Comparison (J := opposite J) (fun a => letters₃ (K a)) h.action (Z := R.at₃) P.ends₃)

/-- Lemma 12.1, with the hypotheses on the common diagram and both
labellings. The strict source of each chart may be any free computad.
Only the stated generator preservation is needed for its transitions.
The conclusion includes extension over any nested pair of stable
factor-closed families, relative to the full given natural path. -/
theorem lemma_12_1 (B : Sides R) (i : Injective R) (p : PresentsEach R)
    (c : ∀ j a, ComponentComparison ((B.labelled j).mark a)) : NaturalPaths B := by
  obtain ⟨H⟩ := common_of_presentations p i
  exact ⟨fun P h => first_families H P h,
    fun P h => plane_families H P h (fun j a => (c j a).coverage),
    fun P h => volume_families H P h⟩

end
end WeakUnits.Cells.Algebraic
