module
public import WeakUnits.PureReplacement

@[expose] public section

/-! # The highest globe, its boundary and principal positive arrows -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


abbrev peak (n : Nat) : (siteCat n).Obj :=
  some ⟨(topGlobe n).obj,pure_globe n _ (topGlobe n).globe⟩

theorem peak_real (n) : peak n ≠ (siteCat n).pt := fun h => nomatch h
theorem peak_globe (n) : (system n).globe (peak n) := (topGlobe n).globe
theorem peak_high (n) : ¬ low n (peak n) := (tall_iff n _).mp (top_tall n)

theorem high_globe {a : (siteCat n).Obj} (k : (system n).globe a) (p : ¬ low n a) :
    a = peak n := by
  cases a with
  | none => exact (p trivial).elim
  | some a => exact congrArg some (Subtype.ext (top_of_tall n _ ((tall_iff n _).mpr p) k))

theorem interval {m l : Nat} {f : Arrow m l} (h : Increasing f) (k : l ≤ 1) :
    Support.Ordinal.Inert f := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    have a := h 0 (i+1) (Nat.zero_le _) hi (Nat.succ_pos i)
    have b := f.bound (i+1) hi
    have u : i = 0 := by
      apply Classical.byContradiction
      intro u
      have p := h 0 i (Nat.zero_le _) (Nat.le_of_succ_le hi) (by omega)
      have q := h i (i+1) (Nat.le_of_succ_le hi) hi (Nat.lt_succ_self i)
      omega
    subst i
    change f.atV (0+1) hi = f.atV 0 (Nat.zero_le _) + 1
    omega

theorem into_globe (n) {x y} (f : (theta n).hom x y)
    (p : (site n).has f) (g : (Support.thetaSystem n).globe y) :
    (Support.thetaSystem n).inert f := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact ⟨interval p.1 g.1,fun i j e => ih (Hom.inner f i j e) (p.2 i j e) (g.2 j)⟩

theorem globe_pre {a : (siteCat n).Obj} (f : (siteCat n).hom a (peak n)) :
    (system n).inert f := by
  cases a with
  | none => cases f
  | some a => exact into_globe n f.val f.property (topGlobe n).globe

theorem only_top {a : (siteCat n).Obj} (f : (siteCat n).hom a (peak n)) (k : ¬ low n a) :
    a = peak n ∧ HEq f ((siteCat n).unit a) := by
  obtain rfl : a = peak n := high_globe ((system n).subglobe (globe_pre f) (peak_globe n)) k
  exact (system n).rigid (globe_pre f) rfl

theorem top_boundary (n) : (bound n).sk (peak n) = (system n).proper (peak n) := by
  apply Part.ext
  intro a f
  rw [skeleton f (peak_real n),(system n).proper_iff f]
  constructor
  · intro l p
    exact peak_high n ((bound n).active p l)
  intro p
  apply Classical.byContradiction
  intro l
  obtain ⟨rfl,e⟩ := only_top f l
  exact p ((eq_of_heq e).symm ▸ (system n).active_id _)


end
end WeakUnits.Theta.Positive.PureSite
