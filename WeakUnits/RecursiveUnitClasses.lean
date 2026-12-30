module
public import WeakUnits.RealizedCellRelations

@[expose] public section

/-! # Up to equivalence in all four hom realizations -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Positive
noncomputable section
namespace Recursive
variable {U V W : Four.{0}} (r : Recursive U) (s : Recursive V) (u : StrictMap U V)
/-- Definition 7.1, with a separate existential witness in the target
for the image of each weak unit. The relations are defined in the
realized homs before passing to the cellwise criterion. -/
structure UpToUnits (u : StrictMap U V) : Prop where
  one : Step.Carries (onObjects u.obj) u.one
    (fun _ _ v => r.unit₁ v) (fun _ _ v => s.unit₁ v) (same₁ V)
  two : Step.Carries u.one u.two
    (fun _ _ v => r.unit₂ v) (fun _ _ v => s.unit₂ v) (same₂ V)
  three : Step.Carries u.two u.three
    (fun _ _ v => r.unit₃ v) (fun _ _ v => s.unit₃ v) (same₃ V)
  four : Step.Carries u.three u.four
    (fun _ _ v => r.unit₄ v) (fun _ _ v => s.unit₄ v) (same₄ V)

theorem upTo_iff_unital : UpToUnits r s u ↔ StrictMap.Unital u := by
  have h₁ := Step.carries_iff (p := (onObjects u.obj)) (q := u.one)
    s.coherent.one s.same₁_eq (fun _ _ v => r.unit₁_iff v) (fun _ _ v => s.unit₁_iff v)
  have h₂ := Step.carries_iff (p := u.one) (q := u.two)
    s.coherent.two s.same₂_eq (fun _ _ v => r.unit₂_iff v) (fun _ _ v => s.unit₂_iff v)
  have h₃ := Step.carries_iff (p := u.two) (q := u.three)
    s.coherent.three s.same₃_eq (fun _ _ v => r.unit₃_iff v) (fun _ _ v => s.unit₃_iff v)
  have h₄ := Step.carries_iff (p := u.three) (q := u.four)
    s.coherent.top (same₄_eq (U := V)) (fun _ _ v => r.unit₄_iff v) (fun _ _ v => s.unit₄_iff v)
  exact ⟨fun h => ⟨h₁.mp h.one,h₂.mp h.two,h₃.mp h.three,h₄.mp h.four⟩,
    fun h => ⟨h₁.mpr h.one,h₂.mpr h.two,h₃.mpr h.three,h₄.mpr h.four⟩⟩

theorem upTo_iff : UpToUnits r s u ↔ PreservesUnits r s u :=
  (r.upTo_iff_unital s u).trans (r.maps_iff s u).symm

end Recursive
end
end WeakUnits.Cells.Native.FourNerve
