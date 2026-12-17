module
public import WeakUnits.AllFaces
public import WeakUnits.RectangularIndex
public import WeakUnits.MarkedAdjunction

@[expose] public section

/-! # The first globe collapse in each dimension and its two sections -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

open Strings Collapse.Wreath Positive
namespace Disks

theorem terminal (n) : ∀ {x} (f : (theta n).hom x (theta n).pt),
    (Support.thetaSystem n).active f := by
  cases n with
  | zero => exact fun _ => trivial
  | succ n =>
    intro x f
    exact ⟨⟨Nat.eq_zero_of_le_zero (Nat.le_trans (Hom.outer f).first_le (Hom.outer f).last_le),
      Nat.eq_zero_of_le_zero (Hom.outer f).last_le⟩,fun _ j => Fin.elim0 j⟩

theorem point (n) : (Support.thetaSystem n).globe (theta n).pt := by
  cases n with
  | zero => trivial
  | succ n => exact pt_globe _

noncomputable def first (n) : GlobeFaces (Support.thetaSystem (n+1))
    (theta (n+1)).pt (susp (theta n).pt) where
  face e := if e then target _ else source _
  embedded e := by cases e <;> exact vertex_inert _ _ _
  misses e h := by
    cases e
    · exact Nat.zero_ne_one h.1.2
    exact Nat.one_ne_zero h.1.1
  cover := by
    intro X f h
    let a : Arrow (Shape.len X) 1 := Hom.outer f
    have k : ¬ Support.Ordinal.Active a := fun u => h ⟨u,fun i j t => terminal n (Hom.inner f i j t)⟩
    have c : a.last = 0 ∨ a.first = 1 := by
      have := a.last_le
      have := a.first_le
      unfold Support.Ordinal.Active at k
      omega
    rcases c with c|c
    · refine ⟨false,(theta (n+1)).last X,horizontal_ext (Arrow.ext ?_)⟩
      intro i hi
      exact (Nat.eq_zero_of_le_zero (Nat.le_trans (a.high i hi) (Nat.le_of_eq c))).symm
    refine ⟨true,(theta (n+1)).last X,horizontal_ext (Arrow.ext ?_)⟩
    intro i hi
    exact Nat.le_antisymm (Nat.le_trans (Nat.le_of_eq c.symm) (a.low i hi)) (a.bound i hi)
  meet := by
    intro X f g
    constructor
    · intro e
      exact (Nat.zero_ne_one (congrArg (fun t : Hom X (susp (theta n).pt) =>
        t.outer.first) e)).elim
    rintro ⟨_,h⟩
    exact (h (terminal _ f)).elim

structure Pair (n : Nat) where
  low : (theta n).Obj
  high : (theta n).Obj
  isLow : (Support.thetaSystem n).globe low
  isHigh : (Support.thetaSystem n).globe high
  faces : GlobeFaces (Support.thetaSystem n) low high
  down : (theta n).hom high low
  split : ∀ e, (theta n).mul (faces.face e) down = (theta n).unit low

noncomputable def start (n) : Pair (n+1) where
  low := (theta (n+1)).pt
  high := susp (theta n).pt
  isLow := point _
  isHigh := ⟨Nat.le_refl _,fun _ => point _⟩
  faces := first n
  down := (theta (n+1)).last _
  split _ := point_one rfl

noncomputable def step (p : Pair n) : Pair (n+1) where
  low := susp p.low
  high := susp p.high
  isLow := ⟨Nat.le_refl _,fun _ => p.isLow⟩
  isHigh := ⟨Nat.le_refl _,fun _ => p.isHigh⟩
  faces := p.faces.next
  down := up p.down
  split e := (up_mul (p.faces.face e) p.down).trans
    ((congrArg up (p.split e)).trans (up_unit _))

noncomputable def pair : (n : Nat) → Fin n → Pair n
  | 0 => Fin.elim0
  | n+1 => Fin.cases (start n) (fun i => step (pair n i))

end Disks
end WeakUnits.Theta
