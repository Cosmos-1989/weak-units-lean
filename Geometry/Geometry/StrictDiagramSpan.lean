module
public import Geometry.NaturalPureLabels

@[expose] public section

/-! # Proposition 12.3 on the unaugmented site with strict natural transformations -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Labelled Sides)
open Cells Cells.Native

open Cells.Algebraic (source recDiagram)
open Categories (Base)

variable {Y : J ⥤ Pure}

variable (A : Fin 2 → J ⥤ Base Algebraic.source) (p : ∀ j, pureNerve (A j) ⟶ Y)

abbrev paired :=
  Theta.Indexed.ModelDiagram.sides (fun j => recDiagram (sourceData (A j)))
    (fun j => naturalLabels (A j) Y (p j))

/-- Only the presentations of the individual values are used. The
hypothesis on each labelling is the rectangular comparison of §9. -/
theorem proposition_12_3 (h : PositiveFibrant Y) (u : ∀ x, ObjectPresentation (Y.obj x))
    (c : ∀ j, Compares h (p j) u) : WeakSpan A := by
  have k := fun j => (compares_iff h (p j) u).mp (c j)
  obtain ⟨M,t⟩ := Algebraic.proposition_12_3 (fun j => sourceData (A j))
    h.injective (presents_each h u) (fun j => naturalLabels _ _ (p j)) k
  exact span_of_changes A M t

theorem lemma_12_1 (h : PositiveFibrant Y) (u : ∀ x, ObjectPresentation (Y.obj x))
    (c : ∀ j, Compares h (p j) u) : Geometry.NaturalFamilies (paired A p) :=
  Geometry.lemma_12_1 (paired A p) h.injective (presents_each h u)
    (fun j => (compares_iff h (p j) u).mp (c j))

/-- Allow the two sides to use different presentations of each value. -/
theorem different_models (h : PositiveFibrant Y)
    (u : ∀ _ : Fin 2, ∀ x, ObjectPresentation (Y.obj x))
    (c : ∀ j, Compares h (p j) (u j)) :
    Geometry.NaturalFamilies (paired A p) ∧ WeakSpan A := by
  have d (j) : Compares h (p j) (u 0) :=
    (compares_iff h (p j) (u 0)).mpr ((compares_iff h (p j) (u j)).mp (c j))
  exact ⟨lemma_12_1 A p h (u 0) d,proposition_12_3 A p h (u 0) d⟩

end
end WeakUnits.Geometry.Sites.Diagrams
