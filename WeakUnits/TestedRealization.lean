module
public import WeakUnits.VisibleLabelPaths
public import WeakUnits.RecognitionConverse

@[expose] public section

/-! # Recognition and the strict comparison in arbitrary dimension -/
namespace WeakUnits.Cells.Native.Recognition.Visible
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Pasting (ConnectedBy connectedBy_iff)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {U : Tower w S n} {Y : B → Pre (theta n)}
def Admitted (U : Tower w S n) :=
  ∃ Y : B → Pre (theta n), (∀ a, Theta.Direct.Models (Y a)) ∧ ∃ q : Family U Y, Tests U q

theorem complete {X : Pre (theta n)} (k : Theta.Direct.Models X) : Outer.CompleteSegal X :=
  (Theta.Direct.complete_iff X).mp ⟨k.1,k.2.1⟩

theorem top {X : Pre (theta n)} (k : Theta.Direct.Models X) : Rect.Multi.Top X :=
  (Theta.Direct.top_iff (complete k)).mp k.2.2

theorem displayed (U : Tower w S n) (k : ∀ a, Theta.Direct.Models (Y a))
    (q : Family U Y) (z : Tests U q) :
    U.Recursive ∧ ∀ a, ∃ f : Transform (U.real a) (Y a),
      Realization.Pointwise f ∧ (U.label a).seq (arrow (site n) f) = q a :=
  realization (fun a => complete (k a)) (fun a => top (k a)) ((tests_iff _ _).mp z)

theorem own (r : U.Recursive) :
    (∀ a, Theta.Direct.Models (U.real a)) ∧ Tests U U.label := by
  refine ⟨fun a => ?_,(coherent _ U.complete).mpr (Rectangular.self r)⟩
  have b := (Theta.Direct.complete_iff _).mpr (U.complete a)
  exact ⟨b.1,b.2,(Theta.Direct.top_iff (U.complete a)).mpr (truncated r a)⟩

theorem admits : Admitted U ↔ U.Recursive := by
  constructor
  · rintro ⟨_,k,q,t⟩
    exact (displayed U k q t).1
  intro r
  exact ⟨_,(own r).1,_,(own r).2⟩

end
end WeakUnits.Cells.Native.Recognition.Visible
