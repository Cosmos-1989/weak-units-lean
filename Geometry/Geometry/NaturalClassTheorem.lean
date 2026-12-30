module
public import Geometry.LocalizedFamilyTests

@[expose] public section

/-! # Relative homotopies for two arrows of the localization of diagrams -/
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
variable {A : J ⥤ Base Algebraic.source}
    {L : SSet.{1}} {j : WeakUnits.Geometry.Localization.original (PureAmbient.Families.family J (PureSite.arrows 4)) ⟶ L}
/-- Test the localized arrow by the individual generator comparisons.
The individual witnesses need not be natural in the index. -/
def TestsAt (m : IsLocalization (marked _) i) (n : IsLocalization (marked _) j)
    (A : J ⥤ Base Algebraic.source) (a : ArrowAt j (Diagrams.pureNerve A) T) : Prop :=
  ∀ x : J, IsComparison (P := (A.obj x).val.val) (Z := T.obj x)
    (PureAmbient.Families.restrict n m a x)

theorem tests_iff (m : IsLocalization (marked _) i) (n : IsLocalization (marked _) j)
    (h : PositiveFibrant T) {a : ArrowAt j (Diagrams.pureNerve A) T}
    {p : Diagrams.pureNerve A ⟶ T} (e : ClassOf a p) :
    TestsAt m n A a ↔ ∀ x, Indexed.ComponentComparison ((naturalLabels A T p).mark x) :=
  forall_congr' (intrinsic_iff m n h e)

theorem natural_of_classes (m : IsLocalization (marked _) i) (n : IsLocalization (marked _) j)
    (h : PositiveFibrant T) (d : ∀ x, PureAmbient.PresentedAt i (T.obj x))
    (B : Fin 2 → J ⥤ Base Algebraic.source)
    (a : ∀ k, ArrowAt j (Diagrams.pureNerve (B k)) T)
    (c : ∀ k, TestsAt m n (B k) (a k)) :
    (∃ p : ∀ k, Diagrams.pureNerve (B k) ⟶ T, ∀ k, ClassOf (a k) (p k)) ∧
    ∀ p : ∀ k, Diagrams.pureNerve (B k) ⟶ T, (∀ k, ClassOf (a k) (p k)) →
      OnFree (T := T) (paired B p) := by
  refine ⟨Classical.axiomOfChoice fun k => PureAmbient.Families.represent n h (a k),?_⟩
  exact fun p e => natural_from_image m h d B p fun k =>
    (tests_iff m n h (A := B k) (e k)).mp (c k)

end
end WeakUnits.Geometry.Sites.Diagrams.Families.Universal
