module
public import Geometry.DiagramSpanDetection
public import Geometry.WeakSpanCriterion

@[expose] public section

/-! # Zigzags in the full category of simplicial presheaf diagrams -/
namespace WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels pointwise SinglePath Fibrant)
open Sites.Presented (topTheta completeTheta presheaves basic_iff fibrantDiagrams)
open scoped WeakUnits.Geometry.Sites.Presented
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells.DefinitionSeven (source toCellular fromCellular choose)
open scoped WeakUnits.Geometry.Localization.Wreath
open Joyal.Marked (IsLocalization)
open Theta (theta)
variable {n : ℕ}
open Sites.Presented (Projects)
open Wreath.Resolution (Lifts theta_families family_iff)
open Ordinary (Change)
open Sites.Diagrams (WeakSpan WeakLeg Linked to_changes from_changes)
variable {J : Type} [Category.{0} J]
def includeRaw : Shape ⥤ Base (Raw 4) where
  obj X := ⟨X⟩
  map f := f

def Joined (A B : J ⥤ Shape) :=
  Linked (A ⋙ includeRaw) (B ⋙ includeRaw)

variable {A B C : J ⥤ Shape}

theorem Joined.of_nat (l : A ⟶ B) (h : ∀ j, pointwise _ (l.app j)) : Joined A B :=
  .rel _ _ ⟨CategoryTheory.Functor.whiskerRight l includeRaw,fun j => (basic_iff _).mpr (h j)⟩

theorem Joined.symm (h : Joined A B) : Joined B A :=
  Relation.EqvGen.symm _ _ h

theorem Joined.trans (h : Joined A B) (k : Joined B C) : Joined A C :=
  Relation.EqvGen.trans _ _ _ h k

theorem Joined.eligible (h : Joined A B) (j : J) : Eligible (A.obj j) ↔ Eligible (B.obj j) := by
  suffices ∀ {D E : J ⥤ Base (Raw 4)}, Linked D E →
      (Eligible (D.obj j).val ↔ Eligible (E.obj j).val) from this h
  intro D E e
  induction e with
  | rel _ _ w =>
    obtain ⟨f,p⟩ := w
    exact eligible_change (f.app j) ((basic_iff _).mp (p j))
  | refl => rfl
  | symm _ _ _ t => exact t.symm
  | trans _ _ _ _ _ t v => exact t.trans v

theorem Span.joined {S : J ⥤ Base source} (s : Span A S) : Joined A (S ⋙ display) := by
  obtain ⟨D,l,r,h,w⟩ := s
  exact (Joined.of_nat l h.weak).symm.trans (Joined.of_nat r w)

end
end WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
