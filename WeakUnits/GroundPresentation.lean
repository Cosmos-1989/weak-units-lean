module
public import WeakUnits.RecursiveAssignments

@[expose] public section

/-! # A literal discrete model at every zero-dimensional boundary -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (truncated)
open Labels (ground groundLabel value complete_ground)
noncomputable section
variable {B C : Type} {d w : Nat} {S : Signature B d w} {T : Signature C d w}
namespace Tower

variable (V : Tower w S 0)

def discrete (a : B) : Presentation V a where
  obj := ground (value V.system a)
  complete := complete_ground _
  label := groundLabel V.system a
  presents := by
    have v := Realization.empty_test (V.marks a) _ (groundLabel V.system a).plain
    have z : (groundLabel V.system a).Weak := by
      rintro ⟨⟩
      exact ⟨Pasting.identity _,.refl _,.refl _⟩
    exact ⟨v,Realization.zero z (V.marks a)⟩

theorem ground_stable : Assembly.stable V.marks (fun a => (discrete V a).label) := by
  apply Assembly.zero
  · rintro a ⟨⟩
    exact ⟨Pasting.identity _,.refl _,.refl _⟩
  · intro a x
    exact Pasting.discrete_kan _
  intro a x
  exact Pasting.discrete_kan _

theorem ground_projection (a : B) (x : value V.system a) :
    ((discrete V a).compare.val (theta 0).pt).app (m := 0)
      (((V.label a).val (theta 0).pt).app (m := 0) x) = x :=
  congrArg (fun t : Mor (V.nerve a) (restrict (site 0) (discrete V a).obj) =>
    (t.val (theta 0).pt).app (m := 0) x) (discrete V a).agrees

end Tower
end
end WeakUnits.Cells.Native
