module
public import Geometry.CylinderExtension

@[expose] public section

/-! # Homotopy relative to the full marked labelling -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cylinders
open Disks (globes)
noncomputable section
namespace FullCylinder
variable {n : ℕ} {X Y : Full (theta n)} {P Q : Positive.Space (site n)}
    (A : Marking (globes n) P) (k : Complete X)
    (p : Mor P (restrict (site n) (read X))) (h : (A.valid (read X)).has p.plain)

open Pasting.Arc (atEnd lift_ends constant)

def Relative (A : Marking (globes n) P) (f g : completed A ⟶ X) : Prop :=
  ∃ u : ((read (completed A)).maps (read X)).obj 1,
    atEnd u 0 = (readMap f).plain ∧ atEnd u 1 = (readMap g).plain ∧
    (Realization.test A (label A) (labelled A) (read X)).app u =
      (A.valid (read X)).toSimp.constant
        ((Realization.test A (label A) (labelled A) (read X)).app (readMap f).plain) 1

include k in
theorem relative {f g : completed A ⟶ X} (a : Extends A p f) (b : Extends A p g) :
    Relative A f g := by
  let a' (i : Fin 2) := if i = 0 then (readMap f).plain else (readMap g).plain
  let r := Realization.test A (label A) (labelled A) (read X)
  let z := r.app (readMap f).plain
  have s : ∀ i, r.app (a' i) = atEnd ((A.valid (read X)).toSimp.constant z 1) i := by
    intro i
    rw [constant]
    unfold a'
    split
    · rfl
    exact Subtype.ext (congrArg Mor.plain (b.trans a.symm))
  obtain ⟨u,v,w⟩ := lift_ends (lifting A _ ((complete_iff _).mp k)) a' _ s
  exact ⟨u,v 0,v 1,w⟩

theorem relative_link {f : completed A ⟶ X} (a : Extends A p f) :
    Relative A (f ≫ unit X) (link A k p h) := by
  apply relative A (full (allMarks X)) _ _ (same_labels A k p h)
  exact congrArg (fun r => r.seq (Positive.arrow (site n) (readMap (unit X)))) a

end FullCylinder
end
end WeakUnits.Geometry.Sites.MarkedCompletion
