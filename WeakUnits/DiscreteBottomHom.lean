module
public import WeakUnits.DiscreteRealizationMaps

@[expose] public section

/-! # The actual discrete bottom cells map to the homs of the first completed layer -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (truncated)
open Labels (ground groundLabel value complete_ground)
noncomputable section
variable {B C : Type} {d w : Nat} {S : Signature B d w} {T : Signature C d w}
namespace Tower

variable {A : Layer S} {h : d < w} {U : Tower w A.next 0}
    (r : Recursive (step h A U))

def fromGround {I : Type} {X : Pre (theta 0)} (f : Pasting.Map (Pasting.discrete I) (X.obj ())) :
    Transform (ground I) X where
  val t := by cases t; exact f
  natural := by
    rintro ⟨⟩ ⟨⟩ m ⟨⟩ x
    exact (X.ident (f.app (m := m) x)).symm

def bottom (b : A.Ends) : Transform (U.discrete b).obj (r.test.homTarget b) :=
  fromGround (I := value U.system b) (X := r.test.homTarget b) ((r.test.homLabel b).val ())

theorem bottom_label (b : A.Ends) :
    (U.discrete b).label.seq (arrow (site 0) (bottom r b)) = r.test.homLabel b := by
  apply Mor.ext
  rintro ⟨⟩ m t
  rfl

theorem bottom_equivalence (b : A.Ends) : Pointwise (bottom r b) := by
  rintro ⟨⟩
  have e := (Labels.ground_equivalence U.marks b ()).comp (r.test.comparison b ())
  have u := congrArg (fun z : Mor (U.nerve b) (restrict (site 0) (r.test.homTarget b)) =>
    z.val ()) (r.test.labelled b)
  exact (congrArg Pasting.HEquiv u).mp e

theorem bottom_fixed (b : A.Ends) :
    Realization.Fixed (U.marks b) ((U.discrete b).compare.thenMap (bottom r b))
      (r.test.compare b) := by
  apply Realization.unique _ (r.test.inner_complete b)
  exact (congrArg (fun z => Mor.seq z (arrow (site 0) (bottom r b))) (U.discrete b).agrees).trans
    ((bottom_label r b).trans (r.test.labelled b).symm)

end Tower
end
end WeakUnits.Cells.Native
