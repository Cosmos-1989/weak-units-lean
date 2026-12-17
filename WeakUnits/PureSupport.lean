module
public import WeakUnits.PureShapes
public import WeakUnits.PositiveCancellation

@[expose] public section

/-! # Positive active maps preserve the set of dimensions of maximal generators -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

namespace Rect
variable {D : Cat} {V : Wide D} {W : Wide C}

theorem empty_iff {f : Arrow m n} (u : Increasing f) (v : Support.Ordinal.Active f) :
    m = 0 ↔ n = 0 := by
  constructor
  · rintro rfl
    exact v.2.symm.trans v.1
  rintro rfl
  apply Nat.eq_zero_of_le_zero
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨j,_⟩ := u.hits ⟨0,h⟩
  exact Fin.elim0 j

theorem dimensions (n) {x y : (theta n).Obj} (f : (theta n).hom x y)
    (u : (site n).has f) (v : (Support.thetaSystem n).active f) (d) :
    maximal n x d ↔ maximal n y d := by
  induction n generalizing d with
  | zero => exact Iff.rfl
  | succ n ih =>
    change Hom (C := theta n) x y at f
    have e := empty_iff (f := f.outer) u.1 v.1
    constructor
    · rintro (⟨s,h⟩|⟨i,c,h,w⟩)
      · exact .inl ⟨e.mp s,h⟩
      obtain ⟨j,k⟩ := Increasing.hits u.1 i
      exact .inr ⟨j,c,(ih (f.inner i j k) (u.2 i j k) (v.2 i j k) c).mp h,w⟩
    rintro (⟨s,h⟩|⟨j,c,h,w⟩)
    · exact .inl ⟨e.mpr s,h⟩
    obtain ⟨i,k⟩ := Support.Ordinal.onto v.1 j
    exact .inr ⟨i,c,(ih (f.inner i j k) (u.2 i j k) (v.2 i j k) c).mpr h,w⟩

theorem pure_iff (n) {x y : (theta n).Obj} (f : (theta n).hom x y)
    (u : (site n).has f) (v : (Support.thetaSystem n).active f) :
    Pure n x ↔ Pure n y := by
  unfold Pure
  simp only [dimensions n f u v]

theorem pure_support (n) {x y : (theta n).Obj} (f : (theta n).hom x y)
    (u : (site n).has f) (h : Pure n x) :
    Pure n ((Support.thetaSystem n).image f) :=
  (pure_iff n _ (support n f u) ((Support.thetaSystem n).spec f).1).mp h

end Rect
end Positive
end WeakUnits.Theta
