module
public import WeakUnits.HorizontalMarks

@[expose] public section

/-! # First factors and strings of indecomposables -/
namespace WeakUnits.Interval
open Theta Pasting
variable {C : Type} {A : Category C} {a b c : C}

def Category.Atom (A : Category C) (a : C) :=
  ∀ x y, A.Seq x y a → A.Idle x ∨ A.Idle y

theorem Length.drop {L : Length A} (h : A.Seq a b c) (k : ¬ A.Idle b) :
    L.rank a < L.rank c := by
  rw [L.add h]
  exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero (fun e => k ((L.zero _).mp e)))

theorem Length.first_atom (L : Length A) (h : ¬ A.Idle a) :
    ∃ b c, A.Seq b c a ∧ ¬ A.Idle b ∧ A.Atom b := by
  suffices ∀ n x y, L.rank x ≤ n → A.Seq x y a → ¬ A.Idle x →
      ∃ b c, A.Seq b c a ∧ ¬ A.Idle b ∧ A.Atom b from
    this _ a _ (Nat.le_refl _) (A.after a) h
  intro n
  induction n with
  | zero =>
    intro x _ le _ k
    exact (k ((L.zero x).mp (Nat.eq_zero_of_le_zero le))).elim
  | succ n ih =>
    intro x y le t k
    by_cases r : A.Atom x
    · exact ⟨x,y,t,k,r⟩
    apply Classical.byContradiction
    intro u
    apply r
    intro w z e
    apply Classical.byContradiction
    intro v
    have d : L.rank w < L.rank x := Length.drop e (fun a => v (.inr a))
    have g : A.dst z = A.src y := e.dst.symm.trans t.1
    exact u (ih w (A.mul z y) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le d le))
      ⟨e.1.trans (A.source g).symm,(A.assoc e.1 g).symm.trans
        ((congrArg (fun t => A.mul t y) e.2).trans t.2)⟩ (fun a => v (.inl a)))

namespace Column
variable (L : Length A)

theorem single_pos (h : ¬ A.Idle a) : (Chain.single A a).Positive := by
  intro i e
  obtain rfl : i = 0 := Fin.ext (by omega)
  apply h
  rw [← Chain.single_total A a]
  exact e

noncomputable def one (h : ¬ A.Idle a) : Column A a :=
  ⟨1,Chain.single A a,Chain.single_total A a,single_pos h⟩

theorem initial (h : ¬ A.Idle a) (p : Column A a) : (one h).Refines p :=
  ⟨Collapse.TopGlobe.endpoints _,⟨rfl,rfl⟩,Chain.single_ext
    (p.total.trans (one h).total.symm)⟩

theorem size (p : Column A a) : p.n ≤ L.rank a := by
  exact Nat.le_trans (L.part p.pos (Nat.zero_le _) (Nat.le_refl _))
    (Nat.le_of_eq (congrArg L.rank p.total))

include L in
theorem atom_size (p : Column A a) (u : A.Atom a) : p.n ≤ 1 := by
  apply Classical.byContradiction
  intro v
  have l : 1 < p.n := Nat.lt_of_not_ge v
  have e := p.path.cut 1 (Nat.le_of_lt l)
  rw [p.total] at e
  rcases u _ _ e with t|t
  · exact p.pos ⟨0,Nat.le_of_lt l⟩ t
  have z := L.part p.pos (Nat.le_of_lt l) (Nat.le_refl _)
  rw [(L.zero _).mpr t] at z
  omega

include L in
theorem atomic (a : C) : ∃ p : Column A a, ∀ i, A.Atom (p.path.edge i) := by
  suffices ∀ n a, L.rank a ≤ n → ∃ p : Column A a, ∀ i, A.Atom (p.path.edge i) from
    this _ a (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro a h
    exact ⟨⟨0,.point A (A.src a) 0,((L.zero _).mp (Nat.eq_zero_of_le_zero h)).symm,
      fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro a h
    by_cases z : A.Idle a
    · exact ⟨⟨0,.point A (A.src a) 0,z.symm,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
    obtain ⟨x,y,e,g,t⟩ := L.first_atom z
    have m : L.rank x ≠ 0 := fun k => g ((L.zero _).mp k)
    rw [L.add e] at h
    obtain ⟨p,v⟩ := ih y (by omega)
    have k := e.1.trans (congrArg A.src p.total.symm)
    have eq : (Chain.cons x p.path k).total = a :=
      (congrArg (A.mul x) p.total).trans e.2
    refine ⟨⟨_,_,eq,?_⟩,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [Chain.cons_head]; exact g
      | succ i => exact p.pos i
    intro i
    change Fin (p.n+1) at i
    cases i using Fin.cases with
    | zero =>
      change A.Atom ((Chain.cons x p.path k).edge 0)
      rw [Chain.cons_head]; exact t
    | succ i => exact v i

end Column
end WeakUnits.Interval
