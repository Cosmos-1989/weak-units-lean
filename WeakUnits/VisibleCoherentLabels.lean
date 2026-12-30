module
public import WeakUnits.VisibleRecursiveUnits

@[expose] public section

/-! # Every coherent rectangular labelling is tested on a positive representative -/
namespace WeakUnits.Cells.Native.Recognition.Visible
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Pasting (ConnectedBy connectedBy_iff)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {U : Tower w S n} {Y : B → Pre (theta n)}
open Rectangular (Label Covered Same restrictLabel)

theorem read_iff (k : ∀ a, Theta.Direct.Models (Y a)) (u : Label U Y) :
    Covered u ↔ ∃ q : Family U Y, Same (restrictLabel q) u ∧ Tests U q := by
  have l := fun a => complete (k a)
  constructor
  · intro t
    obtain ⟨q,e⟩ := Rectangular.represent l u
    exact ⟨q,e,(tests_iff _ _).mpr ((Rectangular.representative_iff l e).mp t)⟩
  rintro ⟨q,e,t⟩
  exact (Rectangular.representative_iff l e).mpr ((tests_iff _ _).mp t)

theorem coherent_units (U : Globular n) (X : Pre (theta n)) (k : Theta.Direct.Models X)
    (u : Label U (fun _ => X)) (s : Covered u) :
    U.Recursive ∧ ∃ q : Family U (fun _ => X),
      Same (restrictLabel q) u ∧ Tests U q ∧ Units U q ∧ (∀ a, Universal (q a)) ∧
      ∀ a, ∃ f : Transform (U.real a) X, Realization.Pointwise f ∧
        (U.label a).seq (arrow (site n) f) = q a := by
  obtain ⟨q,e,t⟩ := (read_iff (fun _ => k) u).mp s
  obtain ⟨r,b⟩ := displayed U (fun _ => k) q t
  refine ⟨r,q,e,t,units U X k q t,lemma_8_1 U (fun _ => k) q t,b⟩

end
end WeakUnits.Cells.Native.Recognition.Visible
