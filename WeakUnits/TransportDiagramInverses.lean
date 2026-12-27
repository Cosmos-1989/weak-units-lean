module
public import WeakUnits.RelativeIsomorphism
public import WeakUnits.LocalizedInverses

@[expose] public section

/-! # Transporting diagram inverses along a strict relative isomorphism -/

namespace WeakUnits.Rezk.Kan.RelativeIso
open Ordinary (Relative RelFun DiagramInverses LocalizedInverses)
noncomputable section
variable {C D E : Relative.{1,0}} {F : RelFun C D} (h : RelativeIso F)
include h

theorem diagrams : DiagramInverses h.inverse F := by
  unfold DiagramInverses
  rw [h.inv_forward,h.forward_inv]
  exact ⟨fun _ _ => .refl _,.refl _⟩

theorem transport {U : RelFun D E} {V : RelFun E C}
    (a : DiagramInverses (F.follow U) V) : DiagramInverses U (V.follow F) := by
  have e : h.inverse.follow (F.follow U) = U :=
    congrArg (fun g => g.follow U) h.inv_forward
  exact e ▸ h.diagrams.comp a

theorem laws (l : WeakLaws C) : WeakLaws D where
  compose {a b c f g} x y := by
    have w := l.compose (h.inverse.weak _ x) (h.inverse.weak _ y)
    rw [← h.inverse.mul] at w
    have v := F.weak _ w
    change D.weak ((h.inverse.follow F).map (D.mul f g)) at v
    rw [h.inv_forward] at v
    exact v
  cancel {a b c f g} y z := by
    have w := h.inverse.weak _ z
    rw [h.inverse.mul] at w
    have v := F.weak _ (l.cancel (h.inverse.weak _ y) w)
    change D.weak ((h.inverse.follow F).map f) at v
    rw [h.inv_forward] at v
    exact v

end
end WeakUnits.Rezk.Kan.RelativeIso
