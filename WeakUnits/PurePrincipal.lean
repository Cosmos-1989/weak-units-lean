module
public import WeakUnits.PureTopGlobe

@[expose] public section

/-! # The positive principal arrow of a pure shape of full height -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


theorem principal_mem (n) {a} (p : Pure n a) (t : Tall n a) :
    (site n).has ((topGlobe n).arrow a) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    constructor
    · change Increasing (TopGlobe.endpoints (Shape.len a))
      intro i j hi hj v
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      obtain ⟨i,_⟩ := t
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    intro i j _
    obtain ⟨u,v⟩ := Binary.slots p t j
    exact ih u v

variable {a b : (siteCat n).Obj}
def principal {a : (siteCat n).Obj} (t : ¬ low n a) :
    (siteCat n).hom (peak n) a := by
  cases a with
  | none => exact (t trivial).elim
  | some a => exact ⟨_,principal_mem n a.property ((tall_iff n _).mpr t)⟩

theorem principal_active (h : ¬ low n a) : (system n).active (principal h) := by
  cases a with
  | none => exact (h trivial).elim
  | some a => exact (topGlobe n).active _

theorem principal_unique (t : ¬ low n a) {p : (siteCat n).hom (peak n) a}
    (h : (system n).active p) : p = principal t := by
  cases a with
  | none => exact (t trivial).elim
  | some a => exact Subtype.ext (thetaGlobeActiveEq n (topGlobe n).globe h ((topGlobe n).active _))

theorem principal_comp (s : ¬ low n a) (t : ¬ low n b) {f : (siteCat n).hom a b}
    (h : (system n).active f) :
    (siteCat n).mul (principal s) f = principal t :=
  principal_unique t ((system n).active_mul (principal_active s) h)

theorem positive_high (f : (siteCat n).hom a b) (s : ¬ low n a)
    (t : b ≠ (siteCat n).pt) : ¬ low n b :=
  fun k => s (low_pre f k t)

namespace Binary
theorem high (i : Fin n) : ¬ low n (pos i) := (tall_iff n _).mp (isTall n i)
abbrev product (i : Fin n) := principal (high i)
theorem product_active (i : Fin n) : (system n).active (product i) :=
  principal_active (high i)
end Binary


end
end WeakUnits.Theta.Positive.PureSite
