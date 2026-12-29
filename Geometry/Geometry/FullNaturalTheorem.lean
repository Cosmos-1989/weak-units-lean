module
public import Geometry.NaturalMathlibFamilies
public import Geometry.JointPureTarget

@[expose] public section

/-! # Lemma 12.1 and Proposition 12.3 for the same unaugmented comparison data -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}
namespace Families
open Theta.Positive.PureSite Theta.Positive.PureSite.Extension
open Theta.Indexed (Action Parts StrictAction Span Preserves₁ Preserves₂ Preserves₃ Sides)
open Theta.Indexed.Action (Factors)
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
variable {T : J ⥤ Pure} {Z : Source (Index J) (siteCat 4)}

open Categories (Base)
open scoped WeakUnits.Geometry.Localization.Intrinsic

theorem lemma_12_1 (A : Fin 2 → J ⥤ Base Algebraic.source)
    (p : ∀ j, Diagrams.pureNerve (A j) ⟶ T) (h : PositiveFibrant T)
    (u : ∀ x, ObjectPresentation (T.obj x)) (c : ∀ j, Compares h (p j) u) :
    AllFamilies (paired A p) :=
  ofNatural (Extension.lemma_12_1 (paired A p) (fun x => (u x).toPresentation h)
    (fun x => (complete_iff _).mp (u x).complete)
    (fun x => (truncated_iff _).mp (u x).top) h.injective c)

variable {A : Fin 2 → J ⥤ Base cellSource}

theorem natural_span (p : ∀ j, cellNerve (A j) ⟶ T) (h : PositiveFibrant T)
    (u : ∀ _ : Fin 2, ∀ x, ObjectPresentation (T.obj x))
    (c : ∀ j, Compares h (p j) (u j)) :
    AllFamilies (paired (fun j => unpack (A j)) p) ∧ StrictSpan A := by
  have r (j) : Compares h (p j) (u 0) :=
    (compares_iff h (p j) (u 0)).mpr ((compares_iff h (p j) (u j)).mp (c j))
  exact ⟨lemma_12_1 _ p h (u 0) r,(strict_span p h u c).2⟩

theorem compare_diagrams (D : J ⥤ ThetaModels)
    (p : ∀ j, cellNerve (A j) ⟶ commonTarget D) (h : ∀ j, comparison D (p j)) :
    AllFamilies (paired (fun j => unpack (A j)) p) ∧ StrictSpan A :=
  natural_span p (target_injective D) (fun _ => commonModel D) h

end Families
end
end WeakUnits.Geometry.Sites.Diagrams
