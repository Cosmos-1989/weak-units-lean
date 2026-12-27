module
public import WeakUnits.FourIntrinsicMarks
public import WeakUnits.FinitePreservation

@[expose] public section

/-! # Exact comparison of the two recursive source predicates in dimension four -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf ClassOf atoms down Correct Related)
open Labels.Arrays (UnitMarking Admits point_marks)
open Disks (globes)
variable {U V W : Four.{0}}

theorem admissibility : (tower U).Recursive ↔ Recursive U := by
  constructor
  · intro r
    have s := (Tower.admits_iff (U := stage₁ U) (h := by decide) (intrinsic₀ r.tail)).mp r
    have t := (Tower.admits_iff (U := stage₂ U) (h := by decide) (intrinsic₁ s.1.tail)).mp s.1
    have v := (Tower.admits_iff (U := stage₃ U) (h := by decide) (intrinsic₂ t.1.tail)).mp t.1
    have u := (Tower.admits_iff (U := stage₄ U) (h := by decide) (intrinsic₃ U)).mp v.1
    exact ⟨u.2,v.2,t.2,s.2⟩
  intro r
  have u : (stage₃ U).Recursive :=
    (Tower.admits_iff (U := stage₄ U) (h := by decide) (intrinsic₃ U)).mpr ⟨trivial,r.row₃⟩
  have v : (stage₂ U).Recursive :=
    (Tower.admits_iff (U := stage₃ U) (h := by decide) (intrinsic₂ u)).mpr ⟨u,r.row₂⟩
  have t : (stage₁ U).Recursive :=
    (Tower.admits_iff (U := stage₂ U) (h := by decide) (intrinsic₁ v)).mpr ⟨v,r.row₁⟩
  exact (Tower.admits_iff (U := stage₁ U) (h := by decide) (intrinsic₀ t)).mpr ⟨t,r.row₀⟩

theorem Recursive.tower (r : Recursive U) : (FourNerve.tower U).Recursive :=
  admissibility.mpr r

theorem Recursive.marks (r : Recursive U) : (FourNerve.tower U).marks .unit = FourNerve.marks U :=
  congrFun (intrinsic₀ r.tower.tail) .unit

theorem Recursive.real (r : Recursive U) : (FourNerve.tower U).real .unit = FourNerve.real U :=
  congrArg Realization.realize r.marks

end
end WeakUnits.Cells.Native.FourNerve
