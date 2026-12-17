module
public import WeakUnits.BasedPrincipal
public import WeakUnits.Weight

@[expose] public section

/-! # Lexicographic inequalities under concatenation and deletion -/
namespace WeakUnits.Theta.Site.Weight

def nil : Weight := ⟨0,0,0⟩
def plus (a b : Weight) : Weight :=
  ⟨a.top+b.top,a.middle+b.middle,a.bottom+b.bottom⟩

/-- Equality of scores is allowed only when the specified condition holds. -/
def Test (a b : Weight) (P : Prop) := a.lt b ∨ a = b ∧ P

variable {a b c d : Weight} {P Q R : Prop}

theorem Test.imp (h : a.Test b P) (u : P → Q) : a.Test b Q :=
  Or.imp id (And.imp_right u) h

theorem Test.trans (h : a.Test b P) (u : b.Test c Q) : a.Test c (P ∧ Q) := by
  rcases h with h|⟨rfl,g⟩ <;> rcases u with u|⟨rfl,k⟩
  · exact .inl (Weight.trans h u)
  · exact .inl h
  · exact .inl u
  · exact .inr ⟨rfl,g,k⟩

theorem Test.add (h : a.Test b P) (k : c.Test d Q) :
    (a.plus c).Test (b.plus d) (P ∧ Q) := by
  rcases h with h|⟨rfl,u⟩ <;> rcases k with k|⟨rfl,v⟩
  · left; simp only [plus,lt] at *; omega
  · left; simp only [plus,lt] at *; omega
  · left; simp only [plus,lt] at *; omega
  exact .inr ⟨rfl,u,v⟩

theorem Test.strict (h : a.Test b P) (u : ¬ P) : a.lt b :=
  h.resolve_right fun e => u e.2

theorem least (x : Weight) : nil.lt x ∨ x = nil := by
  cases x
  simp only [lt,nil,Weight.mk.injEq]
  omega

theorem skipped (h : a = nil → P) : nil.Test a P :=
  (least a).imp id fun e => ⟨e.symm,h e⟩

theorem nil_left (a : Weight) : nil.plus a = a := by simp [plus,nil]
theorem nil_right (a : Weight) : a.plus nil = a := rfl

end WeakUnits.Theta.Site.Weight

namespace WeakUnits.Interval
open Theta Theta.Site Pasting
variable {C : Type} {A : Category C} {m n : Nat}

structure Valuation (A : Category C) where
  score : C → Weight
  zero : ∀ a, score a = Weight.nil ↔ A.Idle a
  plus : ∀ {a b c}, A.Seq a b c → score c = (score a).plus (score b)

namespace Valuation
variable (V : Valuation A)

theorem part_eq_zero {p : Chain A n} (h : p.Positive) {i j a b}
    (e : V.score (p.part i j a b) = Weight.nil) : i = j := by
  by_cases t : i = j
  · exact t
  have l := Nat.lt_of_le_of_ne a t
  have y := V.plus (p.join i (i+1) j (Nat.le_succ _) l b)
  rw [e] at y
  have z : ∀ x w, Weight.nil = Weight.plus x w → x = Weight.nil := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩
    simp only [Weight.nil,Weight.plus,Weight.mk.injEq]
    omega
  exact (h ⟨i,Nat.lt_of_lt_of_le l b⟩ ((V.zero _).mp (z _ _ y))).elim

theorem skipped {p : Chain A n} (h : p.Positive) {i j a b} :
    Weight.nil.Test (V.score (p.part i j a b)) (i = j) :=
  Weight.skipped (V.part_eq_zero h)

theorem subinterval {p : Chain A n} (h : p.Positive) (f : Arrow m n) :
    (V.score (p.res f).total).Test (V.score p.total) (Support.Ordinal.Active f) := by
  have a := f.bound 0 (Nat.zero_le _)
  have b := f.bound m (Nat.le_refl _)
  have l := f.mono 0 m (Nat.zero_le _) (Nat.le_refl _) (Nat.zero_le _)
  have e : (V.score (p.res f).total).Test (V.score (p.res f).total) True := .inr ⟨rfl,trivial⟩
  have k := ((V.skipped (p := p) (a := Nat.zero_le _) (b := a) h).add e).add
    (V.skipped (p := p) (a := b) (b := Nat.le_refl _) h)
  rw [Weight.nil_left,Weight.nil_right] at k
  rw [V.plus (p.cut _ b),V.plus (p.join 0 _ _ (Nat.zero_le _) l b)]
  exact k.imp fun u => ⟨u.1.1.symm,u.2⟩

end Valuation
end WeakUnits.Interval
