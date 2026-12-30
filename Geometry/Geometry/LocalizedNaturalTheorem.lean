module
public import Geometry.UniversalNaturalTheorem
public import Geometry.PureEssentialImage

@[expose] public section

/-! # Natural paths and a single strict DK span from objectwise essential image membership -/
namespace WeakUnits.Geometry.Sites.Diagrams.Families.Universal
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Source Parts StrictAction Sides)
open Theta.Indexed.Computads Theta.Indexed.CellLevel
open Theta.Positive.PureSite.Extension
open Cells Cells.Native Cells.Native.Levels
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure} {Z : Source (Index J) (siteCat 4)}

open Categories (Base)
open scoped WeakUnits.Geometry.Localization.Intrinsic
open WeakUnits.Geometry.Localization Rezk.Kan Joyal.Marked
variable {K : SSet.{1}} {i : WeakUnits.Geometry.Localization.original (PureAmbient.diagrams (PureSite.arrows 4)) ⟶ K}
theorem natural_from_image (m : IsLocalization (marked _) i)
    (h : PositiveFibrant T) (d : ∀ x, PureAmbient.PresentedAt i (T.obj x))
    (A : Fin 2 → J ⥤ Base Algebraic.source)
    (p : ∀ j, Diagrams.pureNerve (A j) ⟶ T)
    (c : ∀ j x, Indexed.ComponentComparison ((naturalLabels (A j) T (p j)).mark x)) :
    OnFree (T := T) (paired A p) := by
  obtain ⟨u⟩ := PureAmbient.each m h d
  exact lemma_12_1 A p h u (fun j => (compares_iff h _ u).mpr (c j))

variable {A : Fin 2 → J ⥤ Base cellSource}

theorem span_from_image (m : IsLocalization (marked _) i)
    (h : PositiveFibrant T) (d : ∀ x, PureAmbient.PresentedAt i (T.obj x))
    (p : ∀ j, cellNerve (A j) ⟶ T)
    (c : ∀ j x, Indexed.ComponentComparison
      ((naturalLabels (unpack (A j)) T (p j)).mark x)) :
    OnFree (T := T) (paired (fun j => unpack (A j)) p) ∧ StrictSpan A := by
  obtain ⟨u⟩ := PureAmbient.each m h d
  exact natural_span p h (fun _ => u) (fun j => (compares_iff h _ u).mpr (c j))

end
end WeakUnits.Geometry.Sites.Diagrams.Families.Universal
