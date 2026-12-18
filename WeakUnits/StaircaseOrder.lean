module
public import WeakUnits.StaircaseTurns

@[expose] public section

/-! # A staircase is minimal among those through all its descending turns -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Mosaic
open Pasting.Horn (misses)
variable {i j r s l : Nat} {J : Nat → Prop} {T : Pre (wreath C)} {B₀ : Support C}

variable {d a b : Nat}

namespace Walk
variable {P Q : Walk d m} {f : Arrow k d} {t : Arrow k m} {w : Arrow k (d+m)}

def Le (P Q : Walk d m) := ∀ i hi, P.y.atV i hi ≤ Q.y.atV i hi

theorem turns_le (a : ∀ i hi, P.Turn i → P.y.atV i hi ≤ Q.y.atV i hi) : P.Le Q := by
  intro i hi
  apply Nat.le_of_not_gt
  intro g
  let B (n : Nat) := ∃ j h, Q.y.atV j h < P.y.atV j h ∧ n = P.y.atV j h + (d - P.x.atV j h)
  have v (i) (hi) : P.y.atV i hi + (d-P.x.atV i hi) ≤ d+m := by
    have := P.y.bound i hi
    omega
  obtain ⟨s,_,⟨j,h,z,rfl⟩,u⟩ := max_in B (d+m) ⟨_,v i hi,i,hi,g,rfl⟩
  apply Nat.not_lt_of_ge (a j h _) z
  have r := P.sum j h
  have s := Q.sum j h
  have := Q.x.bound j h
  refine ⟨h,by omega,by omega,?_⟩
  intro b hb x y
  have c := Q.sum b hb
  have p := P.sum b hb
  have l : Q.y.atV b hb < P.y.atV b hb := by
    rcases Nat.le_total b j with t|t
    · have := Q.y.mono _ _ hb h t
      omega
    have := Q.x.mono _ _ h hb t
    omega
  have := u _ (v b hb) ⟨b,hb,l,rfl⟩
  omega

theorem sum_congr (P : Walk d m) {a b} (ha : a ≤ d+m) (hb : b ≤ d+m) (e : a = b) :
    P.y.atV a ha = P.y.atV b hb := by subst_vars; rfl

theorem Fits.index (q : P.Fits f t) (i) (hi : i ≤ k) {b} (hb : b ≤ d+m)
    (e : f.atV i hi + t.atV i hi = b) : P.y.atV b hb = t.atV i hi :=
  (P.sum_congr _ _ e.symm).trans (q i hi)

theorem Fits.controls (q : P.Fits f t) : (through f t).Le P := by
  intro i hi
  change atTime f t i hi ≤ _
  have p := P.sum i hi
  have := P.x.bound i hi
  rcases driven f t i hi with g|⟨a,l,u,z⟩
  · omega
  let j := f.atV a l + t.atV a l
  have hj : j ≤ d+m := Nat.add_le_add (f.bound _ _) (t.bound _ _)
  have jv : j = f.atV a l + t.atV a l := rfl
  have y := q.index a l hj rfl
  have x := P.sum j hj
  rcases Nat.le_total i j with w|w
  · have := P.x.mono _ _ hi hj w
    omega
  have := P.y.mono _ _ hj hi w
  omega

end Walk
end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
