module
public import WeakUnits.VisibleRecognition

@[expose] public section

/-! # The relation of a labelling agrees with the intrinsic equivalence classes -/
namespace WeakUnits.Cells.Native.Recognition.Visible
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Pasting (ConnectedBy connectedBy_iff)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {U : Tower w S n} {Y : B → Pre (theta n)}
variable {V : Tower w A.next n} {X : B → Pre (theta (n+1))}

theorem relation_eq (q : Family U Y) (k : ∀ a, Theta.Direct.Models (Y a)) (s : Tests U q) :
    relation q = Labels.ClassOf U.marks := by
  have r := recognize (fun a => complete (k a)) (fun a => top (k a)) ((tests_iff _ q).mp s)
  funext a x y
  exact propext (connectedBy_iff.trans
    (classes q U.marks ((r.presents (fun a => complete (k a))).1 a) x y).symm)

end
end WeakUnits.Cells.Native.Recognition.Visible
