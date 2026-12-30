module
public import WeakUnits.RecursiveUnitClasses

@[expose] public section

/-! # A local lifting criterion independent of the source unit witnesses -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Positive
noncomputable section
namespace Recursive
variable {U V W : Four.{0}} (r : Recursive U) (s : Recursive V) (u : StrictMap U V)
/-- This test only asks for preimages of the realized target units.
The preimage need not be a unit. -/
structure Hits (u : StrictMap U V) : Prop where
  one : Step.HitsUnits (onObjects u.obj) u.one (same₁ V) (fun _ _ v => s.unit₁ v)
  two : Step.HitsUnits u.one u.two (same₂ V) (fun _ _ v => s.unit₂ v)
  three : Step.HitsUnits u.two u.three (same₃ V) (fun _ _ v => s.unit₃ v)
  four : Step.HitsUnits u.three u.four (same₄ V) (fun _ _ v => s.unit₄ v)

theorem upTo_iff_hits : UpToUnits r s u ↔ Hits s u := by
  rw [upTo_iff_unital]
  have h₄ :=
    Step.keeps_iff_hits (p := u.three) (q := u.four)
      r.coherent.top s.coherent.top (fun _ _ _ h => congrArg _ h)
      (same₄_eq (U := V)) (fun _ _ v => s.unit₄_iff v)
  have h₃ (z : StrictMap.Keeps u.three u.four 3 rfl U.equal4 V.equal4) :=
    Step.keeps_iff_hits (p := u.two) (q := u.three)
      r.coherent.three s.coherent.three (u.three.respects_adjacent u.four z)
      s.same₃_eq (fun _ _ v => s.unit₃_iff v)
  have h₂ (z : StrictMap.Keeps u.two u.three 2 rfl U.rel3 V.rel3) :=
    Step.keeps_iff_hits (p := u.one) (q := u.two)
      r.coherent.two s.coherent.two (u.two.respects_adjacent u.three z)
      s.same₂_eq (fun _ _ v => s.unit₂_iff v)
  have h₁ (z : StrictMap.Keeps u.one u.two 1 rfl U.rel2 V.rel2) :=
    Step.keeps_iff_hits (p := (onObjects u.obj)) (q := u.one)
      r.coherent.one s.coherent.one (u.one.respects_adjacent u.two z)
      s.same₁_eq (fun _ _ v => s.unit₁_iff v)
  constructor
  · intro h
    exact ⟨(h₁ h.two).mp h.one,(h₂ h.three).mp h.two,
      (h₃ h.four).mp h.three,h₄.mp h.four⟩
  intro h
  have l := h₄.mpr h.four
  have k := (h₃ l).mpr h.three
  have j := (h₂ k).mpr h.two
  exact ⟨(h₁ j).mpr h.one,j,k,l⟩

end Recursive
end
end WeakUnits.Cells.Native.FourNerve
