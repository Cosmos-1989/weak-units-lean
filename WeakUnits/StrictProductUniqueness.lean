module
public import WeakUnits.StrictProductEquations

@[expose] public section

/-! # The rules determine all strict products and actions uniquely -/
namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
namespace Rules
variable {w : Nat} {a b : Rules w} (ha : a.Laws) (hb : b.Laws)
include ha hb
theorem same_compose : @a.compose = @b.compose := by
  funext B C D d n S T R f g U V L p q
  induction p generalizing D with
  | last p =>
    cases q with
    | last q => rw [ha.seq₀,hb.seq₀]
  | step p _ ih =>
    cases q with
    | step q v => rw [ha.seq₁,hb.seq₁,ih]

theorem same_prod : @a.prod = @b.prod := by
  funext B C D d n S T R f g U V
  induction U generalizing C D with
  | last A =>
    cases V with
    | last L => rw [ha.prod₀,hb.prod₀]
  | step h A U ih =>
    cases V with
    | step _ L V =>
      rw [ha.prod₁,hb.prod₁,ih]

theorem same_mul : @a.mul = @b.mul := by
  funext B D d n S R i f g k U V o p q
  induction p with
  | last p =>
    cases q with
    | last q => rw [ha.mul₀,hb.mul₀]
  | step p _ ih =>
    cases q with
    | step q v => rw [ha.mul₁,hb.mul₁,ih]

theorem unique : a = b := by
  have l := same_compose ha hb
  have m := same_prod ha hb
  have r := same_mul ha hb
  cases a
  cases b
  cases l
  cases m
  cases r
  rfl

end Rules
end
end WeakUnits.Cells.Native.Tower.Tensor
