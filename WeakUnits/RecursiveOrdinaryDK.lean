module
public import WeakUnits.HitRecursiveUnits

@[expose] public section

/-! # The ordinary category of classes and the realized hom test -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Positive
noncomputable section
namespace Recursive
variable {U V W : Four.{0}} {r : Recursive U} {s : Recursive V} {u : StrictMap U V}
namespace UpToUnits
variable (a : UpToUnits r s u)
include a in
theorem unital : StrictMap.Unital u := (r.upTo_iff_unital s u).mp a

/-- The actual functor on object truncations, whose hom sets are
quotients of the original one-cells. -/
def ordinary := a.unital.outer r.coherent s.coherent

theorem essentiallySurjective :
    Ordinary.EssentiallySurjective a.ordinary ↔
      ∀ y : V.O, ∃ x : U.O, same₀ V PUnit.unit (u.obj x) y := by
  rw [s.same₀_eq]
  exact (onObjects u.obj).essentiallySurjective_iff u.one r.coherent.one s.coherent.one
    a.unital.respects_one a.unital.one PUnit.unit

/-- Definition 7.1. The second test is objectwise equivalence of the
completed homs for all pairs of source objects. -/
def DwyerKan : Prop :=
  Ordinary.EssentiallySurjective a.ordinary ∧ Labels.EquivAll (keeps₁ a.unital)

theorem criterion : a.DwyerKan ↔ DK a.unital := by
  unfold DwyerKan
  rw [a.essentiallySurjective,s.same₀_eq]
  exact Iff.rfl

theorem weak : a.DwyerKan ↔ StrictMap.Weak u :=
  a.criterion.trans (r.weak_iff s a.unital).symm

theorem truncations :
    a.DwyerKan ↔ a.unital.TruncationEquivalences r.coherent s.coherent :=
  a.weak.trans (a.unital.weak_iff_truncations r.coherent s.coherent)

theorem realization : a.DwyerKan ↔ Realization.Pointwise (action a.unital) :=
  a.criterion.trans (r.dk s a.unital).symm

end UpToUnits
end Recursive
end
end WeakUnits.Cells.Native.FourNerve
