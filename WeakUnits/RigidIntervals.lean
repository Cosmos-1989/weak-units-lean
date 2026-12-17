module
public import WeakUnits.BoundaryRanks

@[expose] public section

/-! # A labelled subdivision determines the active map of ordinals -/
namespace WeakUnits.Interval
open Theta Pasting
variable {C : Type} {A : Category C} {m n : Nat}

namespace Length
variable (L : Length A) {p q : Chain A n}

theorem position (h : p.Positive) {i j} (a : i ≤ n) (b : j ≤ n)
    (e : L.rank (p.part 0 i (Nat.zero_le _) a) = L.rank (p.part 0 j (Nat.zero_le _) b)) :
    i = j := by
  rcases Nat.lt_trichotomy i j with t|t|t
  · exact (Nat.ne_of_lt (L.strict h t b) e).elim
  · exact t
  exact (Nat.ne_of_lt (L.strict h t a) e.symm).elim

theorem first {f : Arrow m n} (e : Support.Ordinal.Active f) (p : Chain A n) (i hi) :
    (p.res f).part 0 i (Nat.zero_le _) hi =
      p.part 0 _ (Nat.zero_le _) (f.bound i hi) := p.congr e.1 rfl

include L in
theorem active_unique (h : p.Positive) {f g : Arrow m n}
    (u : Support.Ordinal.Active f) (v : Support.Ordinal.Active g)
    (e : p.res f = p.res g) : f = g := by
  apply Arrow.ext
  intro i hi
  apply L.position h
  rw [← first u p,← first v p,e]

/-- Given the total label and the widths, a binary factorization is forced. -/
def Rigid := ∀ {a b c d e}, A.Seq a b e → A.Seq c d e → L.rank a = L.rank c →
  a = c ∧ b = d

variable {L}
theorem recover (u : L.Rigid) {i j a b} (e : p.part i j a b = q.part i j a b)
    (r : ∀ t : Fin n, i ≤ t.val → t.val < j → L.rank (p.edge t) = L.rank (q.edge t)) :
    ∀ t : Fin n, i ≤ t.val → t.val < j → p.edge t = q.edge t := by
  induction a with
  | refl => intro t g h; omega
  | @step j a ih =>
    have g := p.join i j (j+1) a (Nat.le_succ _) b
    have h := q.join i j (j+1) a (Nat.le_succ _) b
    have y := r ⟨j,b⟩ a (Nat.lt_succ_self j)
    change L.rank (p.part j (j+1) _ b) = L.rank (q.part j (j+1) _ b) at y
    have s := L.add g
    rw [e,L.add h] at s
    rw [e] at g
    have z := u g h (by omega)
    intro t l m
    by_cases w : t.val = j
    · have k : t = ⟨j,b⟩ := Fin.ext w
      subst t
      exact z.2
    exact ih z.1 (fun t a b => r t a (Nat.lt_succ_of_lt b)) t l (by omega)

end Length

/-- Width counts input wires. It is unaffected by cutting a vertical
prefix, though the width of the output need not be the same. -/
structure Measure (A B : Category C) where
  height : Length A
  width : Length B
  upstream : ∀ {x y z}, A.Seq x y z → width.rank x = width.rank z
  across : ∀ {x y z}, B.Seq x y z → height.rank z = height.rank x + height.rank y

structure Grid (A B : Category C) extends Measure A B where
  rigid : width.Rigid

end WeakUnits.Interval
