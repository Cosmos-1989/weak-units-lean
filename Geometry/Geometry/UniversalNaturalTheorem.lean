module
public import Geometry.IntrinsicDiagramFamilies

@[expose] public section

/-! # Lemma 12.1 on arbitrary free diagrams and the strict comparison span of Proposition 12.3 -/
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

theorem lemma_12_1 (A : Fin 2 → J ⥤ Base Algebraic.source)
    (p : ∀ j, Diagrams.pureNerve (A j) ⟶ T) (h : PositiveFibrant T)
    (u : ∀ x, ObjectPresentation (T.obj x)) (c : ∀ j, Compares h (p j) u) :
    OnFree (T := T) (paired A p) :=
  of_towers (T := T) (Indexed.Computads.lemma_12_1 (paired A p)
    (fun x => (u x).toPresentation h) (fun x => (complete_iff _).mp (u x).complete)
    (fun x => (truncated_iff _).mp (u x).top) h.injective c)

variable {A : Fin 2 → J ⥤ Base cellSource}

theorem natural_span (p : ∀ j, cellNerve (A j) ⟶ T) (h : PositiveFibrant T)
    (u : ∀ _ : Fin 2, ∀ x, ObjectPresentation (T.obj x))
    (c : ∀ j, Compares h (p j) (u j)) :
    OnFree (T := T) (paired (fun j => unpack (A j)) p) ∧ StrictSpan A := by
  have r (j) : Compares h (p j) (u 0) :=
    (compares_iff h (p j) (u 0)).mpr ((compares_iff h (p j) (u j)).mp (c j))
  exact ⟨lemma_12_1 _ p h (u 0) r, (strict_span p h u c).2⟩

theorem compare_diagrams (D : J ⥤ ThetaModels)
    (p : ∀ j, cellNerve (A j) ⟶ commonTarget D) (h : ∀ j, comparison D (p j)) :
    OnFree (T := commonTarget D) (paired (fun j => unpack (A j)) p) ∧ StrictSpan A :=
  natural_span p (target_injective D) (fun _ => commonModel D) h

end
end WeakUnits.Geometry.Sites.Diagrams.Families.Universal
