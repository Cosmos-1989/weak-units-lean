module
public import Geometry.LocalizedRelativeTheorem
public import Geometry.LocalizedLabels

@[expose] public section

/-! # Relative comparison for all representatives of two localized arrows -/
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
open Cells.Plane Cells.Plane.Comparison
open PureAmbient (obj)
variable {P : Four.{0}} {A : Fin 2 → Four.{0}}
/-- An arrow in the chosen homotopy category, tested at its source
and target before localization. -/
abbrev ArrowTo (j : original (PureAmbient.diagrams (PureSite.arrows 4)) ⟶ K)
    (P : Four.{0}) (Z : Pure) :=
  (chosenHo j).obj (obj (plain P)) ⟶ (chosenHo j).obj (obj Z)

def IsComparison (a : ArrowTo j P Z) : Prop :=
  ∃ f : plain P ⟶ Z, (chosenHo j).map (X := obj (plain P)) (Y := obj Z) f = a ∧
    ComponentComparison (label f)

theorem comparison_iff (m : IsLocalization (marked _) j)
    (h : Inert.Injective Z) (a : ArrowTo j P Z) :
    IsComparison a ↔ ∀ f : plain P ⟶ Z,
      (chosenHo j).map (X := obj (plain P)) (Y := obj Z) f = a → ComponentComparison (label f) := by
  constructor
  · rintro ⟨g,e,c⟩ f u
    exact (comparison_class m h (f := g) (g := f) (e.trans u.symm)).mp c
  intro k
  obtain ⟨f,e⟩ := PureAmbient.represents m h (A := plain P) a
  exact ⟨f,e,k f e⟩

/-- Prescribe two localized comparison arrows. Every pair of
representatives satisfies the relative conclusion, with endpoints
retained on each intermediate subobject. -/
theorem all_representatives (m : IsLocalization (marked _) j)
    (h : Inert.Injective Z) (d : PureAmbient.PresentedAt j Z)
    (a : ∀ i, ArrowTo j (A i) Z) (c : ∀ i, IsComparison (a i)) :
    (∃ p : ∀ i, plain (A i) ⟶ Z,
      ∀ i, (chosenHo j).map (X := obj (plain (A i))) (Y := obj Z) (p i) = a i) ∧
    ∀ p : ∀ i, plain (A i) ⟶ Z,
      (∀ i, (chosenHo j).map (X := obj (plain (A i))) (Y := obj Z) (p i) = a i) → OnFree p := by
  refine ⟨Classical.axiomOfChoice fun i => PureAmbient.represents m h (A := plain (A i)) (a i),?_⟩
  exact fun p e => comparison_from_image m h d p fun i =>
    (comparison_iff m h (a i)).mp (c i) _ (e i)

end
end WeakUnits.Geometry.Sites.Prescribed.Universal
