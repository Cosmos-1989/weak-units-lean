module
public import WeakUnits.PureSkeleton

@[expose] public section

/-! # A full-dimensional proper support of a binary product is globular -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}

namespace Binary

theorem endpoints {m k : Nat} {u : Arrow m k} (h : Support.Ordinal.Inert u) (l : k ≤ m) :
    Support.Ordinal.Active u := by
  have e : u.last = u.first + m := h m (Nat.le_refl _)
  have b := u.last_le
  constructor <;> omega

theorem outer {X : Shape (theta n)} {f : Hom X (block 2 (topGlobe n).obj)}
    (p : Pure (n+1) X) (t : Tall (n+1) X) (h : Support.Wreath.Inert (Support.thetaSystem n) f)
    (v : ¬ (Support.thetaSystem (n+1)).globe X) :
    Support.Wreath.Active (Support.thetaSystem n) f := by
  have inner (i : Fin X.len) : (Support.thetaSystem n).globe (X.slot i) := by
    obtain ⟨j,l⟩ := Support.Ordinal.covers h.1 i
    exact (Support.thetaSystem n).subglobe (h.2 i j l) (topGlobe n).globe
  have a : 2 ≤ X.len := Nat.lt_of_not_ge (fun k => v ⟨k,inner⟩)
  refine ⟨endpoints h.1 a,?_⟩
  intro i j k
  exact Classical.byContradiction fun z => missing (n := n) (h.2 i j k) z (slots p t i).2

theorem covers (n) (i : Fin n) {x} (f : (theta n).hom x (shape n i))
    (p : Pure n x) (t : Tall n x) (h : (Support.thetaSystem n).inert f)
    (v : ¬ (Support.thetaSystem n).globe x) :
    (Support.thetaSystem n).active f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert f
    refine Fin.cases (fun _ h => outer p t h v) ?_ i
    intro k f h
    change Shape (theta n) at x
    change Hom x (block 1 (shape n k)) at f
    have u : f.outer.first + x.len ≤ 1 := Support.Wreath.length_le (Support.thetaSystem n) h
    have lower : 1 ≤ x.len := by
      obtain ⟨l,_⟩ := t
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt)
    refine ⟨endpoints h.1 lower,?_⟩
    intro a b r
    obtain ⟨c,d⟩ := slots p t a
    apply ih k (f.inner a b r) c d (h.2 _ _ r)
    intro g
    refine v ⟨by change x.len ≤ 1; omega,?_⟩
    intro j
    obtain rfl : a = j := Fin.ext (by omega)
    exact g

end Binary
end
end WeakUnits.Theta.Positive.PureSite
