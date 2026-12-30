module
public import Geometry.NaturalStrictFamilies

@[expose] public section

/-! # The relative path lemma and the DK span on the same two Mathlib diagrams -/
namespace WeakUnits.Geometry.Sites.Diagrams.Free
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Source StrictAction Projection Sides View Preserves₁ Preserves₂ Preserves₃)
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Categories (Base)
noncomputable section
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure} {D E : J → Four.{0}}
variable {A : Fin 2 → J ⥤ Base cellSource}

theorem simultaneous (p : ∀ j, cellNerve (A j) ⟶ T) (h : PositiveFibrant T)
    (u : ∀ _ : Fin 2, ∀ x, ObjectPresentation (T.obj x))
    (c : ∀ j, Compares h (p j) (u j)) :
    All (fun j => unpack (A j)) p ∧ StrictSpan A := by
  obtain ⟨l,r⟩ := Families.natural_span p h u c
  exact ⟨from_families _ _ l,r⟩

theorem compare (D : J ⥤ ThetaModels) (p : ∀ j, cellNerve (A j) ⟶ commonTarget D)
    (h : ∀ j, comparison D (p j)) :
    All (fun j => unpack (A j)) p ∧ StrictSpan A :=
  simultaneous p (target_injective D) (fun _ => commonModel D) h

end
end WeakUnits.Geometry.Sites.Diagrams.Free
