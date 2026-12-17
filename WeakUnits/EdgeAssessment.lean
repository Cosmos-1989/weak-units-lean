module
public import WeakUnits.Assessment

@[expose] public section

/-! # An inert restriction retains the weight only when active -/
namespace WeakUnits.Interval
open Theta Theta.Site Pasting
variable {C : Type} {A : Category C} {m n : Nat}

theorem Chain.cross_edge (q : Chain A n) {f : Arrow m n} (h : Support.Ordinal.Inert f)
    {i j} (e : Cross f i j) : (q.res f).edge i = q.edge j := by
  have l := Support.Ordinal.pos h e
  exact q.congr ((h _ _).trans l.symm)
    ((h _ _).trans (congrArg Nat.succ l.symm))

namespace Enriched.Panel
variable {S : Cat} {D : Enriched S} {X Y : Shape S}

theorem inert_col (p : D.Panel Y) {f : Hom X Y} (h : Support.Ordinal.Inert f.outer)
    {i j} (e : Cross f.outer i j) :
    (p.res f).col i = D.hom.res (f.inner i j e) (p.col j) := by
  change ((p.along (D.pick f i)).res f.outer).edge i = _
  rw [Chain.cross_edge _ h e,edge,D.picked f e]

end Enriched.Panel

namespace Valuation
variable (V : Valuation A)

theorem edges {p q : Chain A m} {P : Fin m → Prop}
    (h : ∀ i, (V.score (p.edge i)).Test (V.score (q.edge i)) (P i)) :
    (V.score p.total).Test (V.score q.total) (∀ i, P i) := by
  have t (j) (b : j ≤ m) :
      (V.score (p.part 0 j (Nat.zero_le _) b)).Test (V.score (q.part 0 j (Nat.zero_le _) b))
        (∀ i : Fin m, i.val < j → P i) := by
    induction j with
    | zero =>
      rw [(V.zero _).mpr (p.idle _ _),(V.zero _).mpr (q.idle _ _)]
      exact .inr ⟨rfl,fun _ k => False.elim (Nat.not_lt_zero _ k)⟩
    | succ j ih =>
      rw [V.plus (p.join _ j _ (Nat.zero_le _) (Nat.le_succ _) b),
        V.plus (q.join _ j _ (Nat.zero_le _) (Nat.le_succ _) b)]
      apply ((ih (Nat.le_of_lt b)).add (h ⟨j,b⟩)).imp
      intro u i w
      by_cases k : i.val = j
      · have e : i = ⟨j,b⟩ := Fin.ext k
        rw [e]
        exact u.2
      exact u.1 _ (by omega)
  exact (t _ (Nat.le_refl _)).imp fun k i => k i i.isLt

theorem inert {p : Chain A m} {q : Chain A n} {f : Arrow m n}
    {P : ∀ i j, Cross f i j → Prop}
    (u : q.Positive) (e : Support.Ordinal.Inert f)
    (k : ∀ i j a, (V.score (p.edge i)).Test (V.score (q.edge j)) (P i j a)) :
    (V.score p.total).Test (V.score q.total)
      (Support.Ordinal.Active f ∧ ∀ i j a, P i j a) := by
  have t (i : Fin m) : (V.score (p.edge i)).Test (V.score ((q.res f).edge i))
      (∀ j a, P i j a) := by
    obtain ⟨j,a⟩ := Support.Ordinal.covers e i
    rw [q.cross_edge e a]
    apply (k _ _ a).imp
    intro r l b
    have g := Fin.ext ((Support.Ordinal.pos e a).trans (Support.Ordinal.pos e b).symm)
    subst l
    exact r
  exact ((V.edges t).trans (V.subinterval u f)).imp And.symm

end Valuation
end WeakUnits.Interval

namespace WeakUnits.Theta.Support
variable {S : Cat} (D : Support S) {x y : S.Obj}

theorem not_active {f : S.hom x y} (u : D.inert f) (h : D.size x < D.size y) :
    ¬ D.active f := by
  intro a
  have e := (D.image_factor (D.active_id x) u).1
  rw [S.left] at e
  exact Nat.ne_of_lt h ((congrArg _ e.symm).trans ((D.active_iff f).mp a))

end WeakUnits.Theta.Support
