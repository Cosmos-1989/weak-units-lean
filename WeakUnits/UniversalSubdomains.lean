module
public import WeakUnits.RebasedEquivalence
public import WeakUnits.FullChangeTheorem

@[expose] public section

/-! # Every subpresheaf of a freely extended two-dimensional source at height four -/
namespace WeakUnits.Theta.Indexed.Computads
open Site Positive Positive.PureSite
open Positive.PureSite.Term (Cell Direct Closed sections)
open Positive.PureSite.Extension
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q A B : Four.{0}}
    {I O : Type} {U V : SetPre (siteCat n)}

open Positive.PureSite.Term (AtomicFamily)
namespace Adjoin
open Assignment Canonical
variable (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out)
open Cells.Plane.Comparison
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)}
open Pasting.Arc (atEnd Joins)

variable (R : Pre (siteCat 4))

abbrev present₂ := (Extension.change ((planeIso X Y).nerve at₂.hi)
  (Presents.lower₂ R)).seq (up₂ X Y R)

theorem inherit₂ : Function.Surjective (present₂ X Y R).part := by
  intro D
  obtain ⟨D₃,rfl⟩ := onto (T := R) (slice₃ Y.out)
    (emptyEnd _) (emptyEnd _) (empty₄ (face_void₄ X Y)) D
  obtain ⟨D₂,rfl⟩ := onto (T := Presents.lower₃ R) (slice₂ Y.out)
    (emptyEnd _) (emptyEnd _) (empty₃ (face_void₃ X Y)) D₃
  let e := (planeIso X Y).nerve at₂.hi
  have g : Extension.image e (Extension.image e.symm D₂) = D₂ := by
    apply Part.ext
    intro x t
    change D₂.has (e.to.app (e.inv.app t)) ↔ D₂.has t
    rw [e.right]
  exact ⟨_,congrArg (up₂ X Y R).part g⟩

theorem core₂ :
    (present₂ X Y R).part (letters₂ (G X Y)).core =
      (up₂ X Y R).part (Y.base (faces_atomic X Y)) :=
  congrArg (up₂ X Y R).part (core_image _ (letters₂ (G X Y)).atomic (match_faces X Y))

theorem lower₂ :
    (present₂ X Y R).part (Term.skeletonOf (nerve₂ (free₂ (G X Y)))) =
      (up₂ X Y R).part (Term.skeletonOf (nerve₂ Y.out)) :=
  congrArg (up₂ X Y R).part
    (sections_image ((planeIso X Y).nerve at₂.hi) Term.empty_closed)

end Adjoin

end
end WeakUnits.Theta.Indexed.Computads
