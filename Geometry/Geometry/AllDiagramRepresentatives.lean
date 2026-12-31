module
public import Geometry.ResolvedDiagramLinks

@[expose] public section

/-! # Recovering all choices of representatives by a single strict span -/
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
variable {A : J ⥤ Shape} {B C : J ⥤ Base source}

theorem joined_iff :
    Joined (B ⋙ display) (C ⋙ display) ↔ WeakSpan ![B,C] :=
  ⟨Joined.common,fun s => s.linked.post realize⟩

theorem Span.unique (a : Span A B) (b : Span A C) : WeakSpan ![B,C] :=
  (a.joined.symm.trans b.joined).common

theorem all_choices :
    Span A B ↔ (∀ j, Eligible (A.obj j)) ∧ WeakSpan ![A ⋙ chooseAll,B] := by
  constructor
  · intro h
    exact ⟨necessary h,Span.unique ((chosen_span A).mp (necessary h)) h⟩
  rintro ⟨e,s⟩
  exact (comparison_iff _ _).mp (((chosen_span A).mp e).joined.trans (joined_iff.mpr s))

/-- The middle diagrams on the left need not be local or fibrant. On the
right both legs are strict transformations in the recursive source. -/
theorem representatives :
    Joined A (B ⋙ display) ↔ (∀ j, Eligible (A.obj j)) ∧
      ∃ (D : J ⥤ Base source) (p : D ⟶ A ⋙ chooseAll) (q : D ⟶ B),
        (∀ j, weak source (p.app j)) ∧ ∀ j, weak source (q.app j) := by
  rw [comparison_iff,all_choices]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨D,c⟩
    obtain ⟨p,a⟩ := c 0
    obtain ⟨q,b⟩ := c 1
    exact ⟨D,p,q,a,b⟩
  rintro ⟨D,p,q,a,b⟩
  refine ⟨D,?_⟩
  intro i
  fin_cases i
  · exact ⟨p,a⟩
  · exact ⟨q,b⟩

end
end WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
