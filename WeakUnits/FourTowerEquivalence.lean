module
public import WeakUnits.FourUnitMaps

@[expose] public section

/-! # Dwyer–Kan tests on the tower and on the explicit four layers coincide -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf ClassOf atoms down Correct Related)
open Labels.Arrays (UnitMarking Admits point_marks)
open Disks (globes)
variable {U V W : Four.{0}}

variable {p : StrictMap U V}

theorem local_dk (s : Recursive V) : (strict p).DK ↔ StrictMap.LocalTest p := by
  change ((onObjects p.obj).OntoMod (Related (n := 3) (N := first V)
      (h := by decide) (tower V).marks) ∧
    p.one.OntoMod (Related (n := 2) (N := second V) (h := by decide) (stage₁ V).marks) ∧
    p.two.OntoMod (Related (n := 1) (N := third V) (h := by decide) (stage₂ V).marks) ∧
    p.three.OntoMod (Related (n := 0) (N := last V) (h := by decide) (stage₃ V).marks) ∧
    ∀ a, Function.Injective (p.four.val a) ∧ Function.Surjective (p.four.val a)) ↔ _
  rw [intrinsic₀ s.tower.tail,intrinsic₁ s.tower.tail.tail,
    intrinsic₂ s.tower.tail.tail.tail,intrinsic₃ V,
    s.comparisons.rel₀,s.comparisons.rel₁,s.comparisons.rel₂,s.comparisons.rel₃]
  exact ⟨fun ⟨a,b,c,d,f⟩ => ⟨a PUnit.unit,b,c,d,f⟩,
    fun t => ⟨fun _ => t.obj,t.one,t.two,t.three,t.four⟩⟩

theorem dk_iff (r : Recursive U) (s : Recursive V) :
    (strict p).DK ↔ StrictMap.Weak p :=
  (local_dk s).trans (StrictMap.weak_iff_test r.coherent s.coherent).symm

end
end WeakUnits.Cells.Native.FourNerve
