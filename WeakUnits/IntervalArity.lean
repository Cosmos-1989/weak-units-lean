module
public import WeakUnits.MeasuredIntervals

@[expose] public section

/-! # Strict increase under extension of a nonempty outer interval -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

namespace String
variable {R : Profile (n+1)} {l m u : Nat} {N : System A.next (site n)}
    {r : Arity (headLayer N)} (s : String N a R.outer) (h : d < 4)

variable (r : Arity (headLayer N))

def amount (t : l < u) (w : u ≤ R.outer.len) :=
  r.count (s.read h l u t w (full R l u))

theorem amount_pos (t : l < u) (w : u ≤ R.outer.len) :
    0 < s.amount h r t w := r.pos _

theorem amount_split (p : l < m) (q : m < u) (w : u ≤ R.outer.len) :
    s.amount h r (Nat.lt_trans p q) w =
      s.amount h r p (Nat.le_trans (Nat.le_of_lt q) w) + s.amount h r q w :=
  (congrArg r.count (s.split h p q w (full R l u)).symm).trans (r.sum _ _ _)

theorem to_left (p : l < u) (w : u ≤ R.outer.len) :
    s.amount h r p w ≤ s.amount h r (Nat.lt_of_le_of_lt (Nat.zero_le _) p) w ∧
    (s.amount h r p w = s.amount h r (Nat.lt_of_le_of_lt (Nat.zero_le _) p) w → l = 0) := by
  rcases Nat.eq_zero_or_pos l with t|t
  · subst l
    exact ⟨Nat.le_refl _,fun _ => rfl⟩
  have e := s.amount_split h r t p w
  have k := s.amount_pos h r t (Nat.le_trans (Nat.le_of_lt p) w)
  omega

theorem to_right (p : l < u) (w : u ≤ R.outer.len) :
    s.amount h r p w ≤ s.amount h r (Nat.lt_of_lt_of_le p w) (Nat.le_refl _) ∧
    (s.amount h r p w = s.amount h r (Nat.lt_of_lt_of_le p w) (Nat.le_refl _) →
      u = R.outer.len) := by
  rcases Nat.eq_or_lt_of_le w with t|t
  · subst u
    exact ⟨Nat.le_refl _,fun _ => rfl⟩
  have e := s.amount_split h r p t (Nat.le_refl _)
  have k := s.amount_pos h r t (Nat.le_refl _)
  omega

theorem covers (p : l < u) (w : u ≤ R.outer.len) (e : Requests R l u) (v : Measured N r)
    (b : s.amount h r R.positive (Nat.le_refl _) ≤ r.count (s.read h l u p w e)) :
    l = 0 ∧ u = R.outer.len ∧ hitsAll e := by
  have t := s.compare_read h v p w e
  have i := s.to_left h r p w
  have j := s.to_right h r (Nat.lt_of_le_of_lt (Nat.zero_le _) p) w
  have a := Nat.le_trans t.1 i.1
  exact ⟨i.2 (Nat.le_antisymm i.1 (Nat.le_trans j.1 (Nat.le_trans b t.1))),
    j.2 (Nat.le_antisymm j.1 (Nat.le_trans b a)),
    t.2 (Nat.le_antisymm t.1 (Nat.le_trans i.1 (Nat.le_trans j.1 b)))⟩

end String

end Native
end
end WeakUnits.Cells
