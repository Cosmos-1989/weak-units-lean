module
public import Geometry.NaturalClassTheorem

@[expose] public section

/-! # Strict diagram spans from localized comparison arrows -/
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
open PureAmbient.Families
open Prescribed.Universal (IsComparison comparison_iff)
variable {B : Fin 2 → J ⥤ Base cellSource}
    {L : SSet.{1}} {j : WeakUnits.Geometry.Localization.original (PureAmbient.Families.family J (PureSite.arrows 4)) ⟶ L}
/-- The input arrows live in the localization of the entire
functor category. No strict natural transformation is part of the data. -/
theorem span_of_classes (m : IsLocalization (marked _) i) (n : IsLocalization (marked _) j)
    (h : PositiveFibrant T) (d : ∀ x, PureAmbient.PresentedAt i (T.obj x))
    (a : ∀ k, ArrowAt j (cellNerve (B k)) T)
    (c : ∀ k, TestsAt m n (unpack (B k)) (a k)) :
    StrictSpan B ∧
    (∃ p : ∀ k, cellNerve (B k) ⟶ T, ∀ k, ClassOf (a k) (p k)) ∧
    ∀ p : ∀ k, cellNerve (B k) ⟶ T, (∀ k, ClassOf (a k) (p k)) →
      OnFree (T := T) (paired (fun k => unpack (B k)) p) := by
  obtain ⟨r,w⟩ := natural_of_classes m n h d (fun k => unpack (B k)) a c
  obtain ⟨p,e⟩ := r
  have s := span_from_image (A := B) m h d p fun k =>
    (tests_iff m n h (A := unpack (B k)) (e k)).mp (c k)
  exact ⟨s.2,⟨p,e⟩,w⟩

end
end WeakUnits.Geometry.Sites.Diagrams.Families.Universal
