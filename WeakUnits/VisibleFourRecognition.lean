module
public import WeakUnits.VisibleCoherentLabels
public import WeakUnits.IntrinsicRecovery
public import WeakUnits.FourAdmissibility

@[expose] public section

/-! # Recognition against the intrinsic four-dimensional source of the main theorem -/
namespace WeakUnits.Cells.Native.Recognition.Visible
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Pasting (ConnectedBy connectedBy_iff)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {U : Tower w S n} {Y : B → Pre (theta n)}
open FourNerve (Intrinsic tower intrinsic_iff admissibility)

theorem intrinsic (A : Four.{0}) : Intrinsic A ↔ Admitted (tower A) :=
  (intrinsic_iff _).trans (admissibility.symm.trans admits.symm)

theorem four (A : Four.{0}) (X : Pre (theta 4)) (k : Theta.Direct.Models X)
    (u : Rectangular.Label (tower A) (fun _ => X)) (s : Rectangular.Covered u) :
    Intrinsic A ∧ ∃ q : Family (tower A) (fun _ => X),
      Rectangular.Same (Rectangular.restrictLabel q) u ∧ Tests (tower A) q ∧ Units (tower A) q ∧
      Universal (q .unit) ∧
      ∃ (f : Transform ((tower A).real .unit) X)
        (g : Transform X ((tower A).real .unit)),
        ((tower A).label .unit).seq (arrow (site 4) f) = q .unit ∧
        Theta.Direct.Interval (f.thenMap g) (Transform.id _) ∧
        Theta.Direct.Interval (g.thenMap f) (Transform.id _) := by
  obtain ⟨r,q,e,t,d,b,w⟩ := coherent_units (tower A) X k u s
  obtain ⟨f,a,c⟩ := w .unit
  obtain ⟨g,l,m⟩ := a.local.inverse ((tower A).complete _) (complete k)
  exact ⟨(intrinsic_iff A).mpr (admissibility.mp r),q,e,t,d,b .unit,f,g,c,
    Theta.Direct.Interval.of_related ((tower A).complete _).fibrant.injective l,
    Theta.Direct.Interval.of_related (complete k).fibrant.injective m⟩

end
end WeakUnits.Cells.Native.Recognition.Visible
