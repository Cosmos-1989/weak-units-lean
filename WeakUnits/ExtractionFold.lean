module
public import WeakUnits.DisplayEquations

@[expose] public section

/-! # The four extraction rules define a partial planar evaluation -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


namespace Ribbon
open PathCode Paths Paths.Shield Triple
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {x y z a b c u v w : Tile G} {R : Amount G}
    {i j k m n : Nat} {l r t : Flank G} {A B C F P Q T L J : Triple (Adjoin G)}
    {d e g f h : Tile (Adjoin G)}

namespace Pivot
variable (s : Pivot G) {X Y Z W : Triple G}

structure Valid (x : Tile G) (r : Option (Display G)) : Prop where
  absent : ¬ s.active x → r = none
  found : s.active x → ∃ p, r = some p ∧ s.Good x p

structure Rule (i : Fin 4) (a b c : Tile G) (l m n : Option (Display G)) : Prop where
  first : ∀ ⦃p q⦄, l = some p → n = some q → if i = 0 then s.Append p b q else s.Push b p q
  second : ∀ ⦃p q⦄, m = some p → n = some q → if i = 0 then s.Prepend a p q else ∃ d, s.Rise a b c p q d

variable {s : Pivot G} {p q r t u₁ u₂ w₁ w₂ p₁ p₂ q₁ q₂ r₁ r₂ : Display G}
open Adjoin

variable {axis : Fin 4} {l m' n' o : Option (Display G)}

theorem Good.valid (h : s.Good a p) : s.Valid a (some p) :=
  ⟨fun e => (e h.active).elim,fun _ => ⟨_,rfl,h⟩⟩

theorem none_valid (h : ¬ s.active a) : s.Valid a none :=
  ⟨fun _ => rfl,fun e => (h e).elim⟩

theorem atom_valid (s : Pivot G) (γ : Sigma G) (v : Subword (Tile.symbol γ.2) s.word) :
    ∃ l, s.Valid (Tile.symbol γ.2) l := by
  by_cases t : s.active (Tile.symbol γ.2)
  · have k : s.first = γ := Present.of_singleton t
    subst γ
    obtain ⟨_,u⟩ := s.base v
    exact ⟨_,u.valid⟩
  exact ⟨_,none_valid t⟩

open Classical in
def atom (s : Pivot G) {w} (g : G w) : Option (Display G) :=
  if h : Subword (Tile.symbol g) s.word then (s.atom_valid ⟨w,g⟩ h).choose else none

theorem first_rule (u : if axis = 0 then s.Append p b q else s.Push b p q) :
    s.Rule axis a b c (some p) none (some q) := by
  constructor
  · intro p' q' e f
    cases e; cases f; exact u
  intro p' _ e; contradiction

theorem second_rule (u : if axis = 0 then s.Prepend a p q else ∃ d, s.Rise a b c p q d) :
    s.Rule axis a b c none (some p) (some q) := by
  constructor
  · intro p' _ e; contradiction
  intro p' q' e f
  cases e; cases f; exact u

theorem possible (h : Product (free (paths E).next G) axis a b c)
    (u : Subword c s.word) (v : s.Valid a l) (w : s.Valid b m') :
    ∃ n, s.Valid c n ∧ s.Rule axis a b c l m' n := by
  by_cases e : s.active a
  · obtain ⟨p,rfl,k⟩ := v.found e
    rw [w.absent ((s.simple u).disjoint h e)]
    cases h with
    | join h x y =>
      rcases Expression.direction h with rfl | rfl
      · obtain ⟨_,g,t⟩ := append (.join h x y) u k
        exact ⟨_,g.valid,first_rule t⟩
      obtain ⟨_,g,t⟩ := push (.join h x y) u k
      exact ⟨_,g.valid,first_rule t⟩
  rw [v.absent e]
  by_cases f : s.active b
  · obtain ⟨p,rfl,k⟩ := w.found f
    cases h with
    | join h x y =>
      rcases Expression.direction h with rfl | rfl
      · obtain ⟨_,g,t⟩ := prepend (.join h x y) u k
        exact ⟨_,g.valid,second_rule t⟩
      obtain ⟨_,d,g,t⟩ := rise (.join h x y) u k
      exact ⟨_,g.valid,second_rule (axis := 1) ⟨d,t⟩⟩
  rw [w.absent f]
  exact ⟨none,none_valid (fun t => ((present_sum h).mp t).elim e f),
    ⟨fun _ _ h => (nomatch h),fun _ _ h => (nomatch h)⟩⟩

def fold (s : Pivot G) : PlanarFold G (Option (Display G)) where
  scope x := Subword x s.word
  restrict p q := q.trans p
  valid := s.Valid
  atom := s.atom
  initial := by
    intro w g h
    rw [atom,dite_eq_left h]
    exact (s.atom_valid ⟨w,g⟩ h).choose_spec
  step := s.Rule
  possible := possible

end Pivot

end Ribbon

end
end WeakUnits.Cells.Plane
