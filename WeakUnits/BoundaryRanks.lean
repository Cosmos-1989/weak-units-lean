module
public import WeakUnits.ExteriorPositive

@[expose] public section

/-! # Positive computads have no nontrivial strings with idle composite -/
namespace WeakUnits.Interval
variable {C : Type} {A : Category C} {m n : Nat}

structure Length (A : Category C) where
  rank : C → Nat
  zero : ∀ x, rank x = 0 ↔ A.Idle x
  add : ∀ {x y z}, A.Seq x y z → rank z = rank x + rank y

namespace Length
variable (L : Length A) {p : Chain A n}

theorem unit (o) : L.rank (A.unit o) = 0 := (L.zero _).mpr (A.idle_unit _)

theorem part (h : p.Positive) {i j} (ij : i ≤ j) (b : j ≤ n) :
    j - i ≤ L.rank (p.part i j ij b) := by
  induction ij with
  | refl => simp
  | @step j a ih =>
    have t : L.rank (p.edge ⟨j,b⟩) ≠ 0 := fun eq => h _ ((L.zero _).mp eq)
    change L.rank (p.part j j.succ (Nat.le_succ j) b) ≠ 0 at t
    have e := ih (Nat.le_of_lt b)
    rw [L.add (p.join _ j _ a (Nat.le_succ j) b)]
    omega

include L in
theorem directed : Directed A := by
  intro n p u e
  have g : n - 0 ≤ L.rank p.total := L.part u _ _
  rw [(L.zero _).mpr e] at g
  omega

theorem strict (h : p.Positive) {i j} (a : i < j) (b : j ≤ n) :
    L.rank (p.part 0 i (Nat.zero_le _) (Nat.le_trans (Nat.le_of_lt a) b)) <
      L.rank (p.part 0 j (Nat.zero_le _) b) := by
  rw [L.add (p.join _ i _ (Nat.zero_le _) (Nat.le_of_lt a) b)]
  have := L.part h (Nat.le_of_lt a) b
  omega

end Length
end WeakUnits.Interval

namespace WeakUnits.Rewriting
open Interval
variable {P : Rules} {Z : Three P}

theorem Step.src_ne (x : Step P) : x.src ≠ [] := by
  intro t
  have := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp t).1).2
  exact P.positive _ this

theorem Step.dst_ne (x : Step P) : x.dst ≠ [] := by
  intro t
  have := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp t).1).2
  exact P.coPositive _ this

theorem Cell.blank {x : Cell P} (h : x.src = []) : x = id [] := by
  suffices x.count = 0 by rw [(zero_iff x).mp this,h]
  obtain ⟨⟨u,v,l,r⟩,rfl⟩ := x.rep
  change u = [] at h
  cases l with
  | nil => rfl
  | cons a l => exact (a.src_ne ((Run.cons_iff.mp r).1.symm.trans h)).elim

theorem Cube.positive_side (a : Action Z) (b : Bool) : (a.atSide b).count ≠ 0 := by
  obtain ⟨D,h⟩ := Board.exists_state (a.atSide b)
  obtain ⟨i,_⟩ := support_nonempty h.symm
  rw [← h]
  exact fun e => List.ne_nil_of_mem (D.finite i) (List.length_eq_zero_iff.mp (D.plot.length.trans e))

theorem Cell3.stationary {x : Cell3 Z} (h : x.src.count = 0) : x = id x.src := by
  apply (zero_iff x).mp
  obtain ⟨⟨u,v,l,r⟩,rfl⟩ := x.rep
  change u.count = 0 at h
  cases l with
  | nil => rfl
  | cons a l =>
    rw [(Run3.cons_iff.mp r).1] at h
    exact (a.positive_side false h).elim

theorem Cell3.blank {x : Cell3 Z} (h : x.src.src = []) : x = id (Cell.id []) := by
  have t := Cell.blank h
  rw [stationary (x := x) (by rw [t]; rfl),t]

noncomputable def planeLength (P : Rules) : Length (free P).vertical where
  rank := Cell.count
  zero := Cell.zero_iff
  add := fun h => (congrArg Cell.count h.2.symm).trans (Cell.count_seq h.1)

noncomputable def planeWidth (P : Rules) : Length (free P).row where
  rank a := a.src.length
  zero a := ⟨fun h => Cell.blank (List.length_eq_zero_iff.mp h),fun h => by
    change a = Cell.id [] at h; rw [h]; rfl⟩
  add := by
    rintro a b _ ⟨_,rfl⟩
    exact (congrArg List.length (Cell.src_tensor a b)).trans List.length_append

noncomputable def spaceLength (Z : Three P) : Length (strict Z).high.vertical where
  rank a := a.src.count
  zero a := by
    change a.src.count = 0 ↔ a = Cell3.id (Cell.id a.src.src)
    refine ⟨fun h => (Cell3.stationary h).trans (congrArg Cell3.id ((Cell.zero_iff _).mp h)),?_⟩
    intro h
    exact congrArg (fun c => Cell.count (Cell3.src c)) h
  add := by
    rintro a b _ ⟨h,rfl⟩
    exact (congrArg Cell.count (Axis.src_lower (a := a) (b := b) (d := .vertical) h)).trans
      (Cell.count_seq h)

noncomputable def spaceWidth (Z : Three P) : Length (strict Z).high.row where
  rank a := a.src.src.length
  zero a := ⟨fun h => Cell3.blank (List.length_eq_zero_iff.mp h),fun h => by
    change a = Cell3.id (Cell.id []) at h; rw [h]; rfl⟩
  add := by
    rintro a b _ ⟨_,rfl⟩
    exact (congrArg (fun x => List.length (Cell.src x)) (Axis.src_lower (d := .horizontal) (a := a) (b := b) trivial)).trans
      ((congrArg List.length (Cell.src_tensor _ _)).trans List.length_append)

end WeakUnits.Rewriting
