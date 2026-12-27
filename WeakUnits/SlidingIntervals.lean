module
public import WeakUnits.SlidingWindow

@[expose] public section

/-! # Multiplication of the labels in a moving flag -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Pasting (Arrow)
open Band
namespace Panel
open Stage Interval
variable {G K : U.Ends → Type} {x y z : Tile G} {n k i j l m r : Nat}

variable {f : Subst G K}

namespace CutChain
variable {a b c : CutChain x n}
variable (a : CutChain x n) (s : Slide f x)

def intervalAt (i j : Nat) : Stage K :=
  if i%2 = 0 then
    if j%2 = 0 then a.old (f := f) (i/2) (j/2) else a.cross s (i/2) (j/2)
  else a.moved s (i/2) (j/2)

theorem totalAt : a.intervalAt s 0 (2*n+1) = cell (f.act x) := by
  rw [intervalAt,ite_eq_left rfl,ite_eq_right (by omega),cross,old,rest,
    show (2*n+1)/2 = n by omega,show 0/2 = 0 by rfl,a.full,a.same a.last,s.last,Stage.right]
  rfl

variable {w : Window}

theorem equalAt (p : a.selected s w i) : a.intervalAt s i i = blank := by
  by_cases e : i%2 = 0
  · rw [intervalAt,ite_eq_left e,ite_eq_left e,old,a.same p.1]
    rfl
  rw [intervalAt,ite_eq_right e,moved,a.same p.1,s.unit _ (a.tail p.1)]

theorem glueAt (p : a.selected s w i) (q : a.selected s w j) (t : a.selected s w k)
    (h : i ≤ j) (v : j ≤ k) :
    mul (a.intervalAt s i j) (a.intervalAt s j k) = a.intervalAt s i k := by
  have l : i/2 ≤ j/2 := by omega
  have r : j/2 ≤ k/2 := by omega
  unfold intervalAt
  by_cases e : i%2 = 0
  · rw [ite_eq_left e,ite_eq_left e]
    by_cases d : j%2 = 0
    · rw [ite_eq_left d,ite_eq_left d]
      split
      · exact a.old_old f p.1 q.1 t.1 l r
      exact a.old_cross s p.1 q.1 t.1 l r
    rw [ite_eq_right d,ite_eq_right d,ite_eq_right (a.ordered s w q t v d)]
    exact a.cross_moved s p.1 q.1 t.1 l r
  rw [ite_eq_right e,ite_eq_right e,ite_eq_right (a.ordered s w p q h e)]
  exact a.moved_moved s p.1 q.1 t.1 l r

theorem notFailedAt (p : a.selected s w i) (q : a.selected s w j) (h : i ≤ j) :
    a.intervalAt s i j ≠ failed := by
  have l := a.glueAt s (a.sel_zero s w) p q (Nat.zero_le _) h
  have e := a.glueAt s (a.sel_zero s w) q (a.sel_last s w) (Nat.zero_le _) (a.sel_bound s w q)
  intro t
  rw [← l,t,Stage.zero,a.totalAt] at e
  contradiction

theorem notBlankAt (p : a.selected s w i) (q : a.selected s w j) (h : i < j) :
    a.intervalAt s i j ≠ blank := by
  rcases Nat.eq_or_lt_of_le (show i/2 ≤ j/2 by omega) with l|l
  · have e : i%2 = 0 := by omega
    have t : a.shifted s (i/2) := p.2.elim (fun u => u.2.1) (fun u => by have := u.1; omega)
    rw [intervalAt,ite_eq_left e,ite_eq_right (by omega),cross,old,← l,a.same p.1]
    exact t
  obtain ⟨b,u⟩ := a.term p.1 q.1 l
  by_cases e : i%2 = 0
  · rw [intervalAt,ite_eq_left e]
    split
    · rw [old,u,mapped]; intro; contradiction
    rw [cross,old,u]
    intro d
    have t := (blank_factors d).1
    rw [mapped] at t
    contradiction
  rw [intervalAt,ite_eq_right e,moved,u]
  exact s.strict b _ (by rw [← u]; exact a.whole_tail p.1 q.1 (Nat.le_of_lt l))

def prism (w : Window) : CutChain (f.act x) (2*n+1) where
  mark := a.selected s w
  first := a.sel_zero s w
  last := a.sel_last s w
  bound := a.sel_bound s w
  middle := a.sel_middle s w
  part := a.intervalAt s
  same p := a.equalAt s p
  full := a.totalAt s
  glue p q u l r := a.glueAt s p q u l r
  term := by
    intro i j p q l
    cases t : a.intervalAt s i j with
    | blank => exact False.elim (a.notBlankAt s p q l t)
    | failed => exact False.elim (a.notFailedAt s p q (Nat.le_of_lt l) t)
    | cell v => exact ⟨v,rfl⟩

end CutChain

end Panel

end
end WeakUnits.Cells.Plane
