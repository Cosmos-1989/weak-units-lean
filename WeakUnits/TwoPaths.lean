module
public import WeakUnits.TransportBoard

@[expose] public section

/-! # The two maximal chains in the ordered square -/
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

namespace Transport
open Square (pieces)
open Repetition (ground)
variable {U V : Sub (simplex m)} {G H L : Part (board S m)}

variable {f : Arrow k 1} {u : Arrow k 1} {g : Arrow k 2}

def path (i : Nat) (h : i ≤ 1) : Walk 1 1 where
  x := triangle 0 (1-i) 1 (Nat.zero_le _) (Nat.sub_le _ _) (Nat.le_refl _)
  y := triangle 0 i 1 (Nat.zero_le _) h (Nat.le_refl _)
  sum a ha := by
    simp only [triangle]
    split <;> try split
    all_goals omega

def Avoid (i : Nat) (f u : Arrow k 1) :=
  ∀ a ha, f.atV a ha ≠ i ∨ u.atV a ha = i

theorem fits_iff (h : i ≤ 1) : (path i h).Fits f u ↔ Avoid i f u := by
  have r (a ha) : (path i h).y.atV _ (Nat.add_le_add (f.bound a ha) (u.bound a ha)) = u.atV a ha ↔
      f.atV a ha ≠ i ∨ u.atV a ha = i := by
    have := f.bound a ha
    have := u.bound a ha
    simp only [path,triangle]
    split <;> try split
    all_goals omega
  exact ⟨fun e a ha => (r a ha).mp (e a ha),fun e a ha => (r a ha).mpr (e a ha)⟩

theorem covers (i : Nat) : Avoid i f u ∨ Avoid (1-i) f u := by
  by_cases e : Avoid i f u
  · exact .inl e
  right
  intro a ha
  apply Classical.byContradiction
  intro l
  apply e
  intro b hb
  have := f.bound a ha
  have := u.bound a ha
  have := f.bound b hb
  have := u.bound b hb
  rcases Nat.le_total a b with q|q
  · have := f.mono _ _ ha hb q
    have := u.mono _ _ ha hb q
    omega
  have := f.mono _ _ hb ha q
  have := u.mono _ _ hb ha q
  omega

theorem across (h : i ≤ 1) :
    Avoid i (g.comp (path (1-i) (Nat.sub_le _ _)).x) (g.comp (path (1-i) (Nat.sub_le _ _)).y) ↔
      misses g 1 := by
  have r (a ha) :
      ((g.comp (path (1-i) (Nat.sub_le _ _)).x).atV a ha ≠ i ∨
      (g.comp (path (1-i) (Nat.sub_le _ _)).y).atV a ha = i) ↔ g.atV a ha ≠ 1 := by
    simp only [Arrow.comp,path,triangle]
    have := g.bound a ha
    split <;> try split
    all_goals omega
  exact ⟨fun e a ha => (r a ha).mp (e a ha),fun e a ha => (r a ha).mpr (e a ha)⟩

theorem along (h : i ≤ 1) :
    ((g.comp (path i h).x).last = (g.comp (path i h).x).first ∨
      (side 1 i).has (g.comp (path i h).y)) ↔ (g.last ≤ 1 ∨ 1 ≤ g.first) := by
  have v := g.last_le
  have l := g.first_le
  have w : (g.comp (path i h).x).last = (g.comp (path i h).x).first ↔
      (i = 0 ∧ 1 ≤ g.first ∨ i = 1 ∧ g.last ≤ 1 ∨ g.first = g.last) := by
    change (if g.last = 0 then 0 else if g.last = 1 then 1-i else 1) =
        (if g.first = 0 then 0 else if g.first = 1 then 1-i else 1) ↔ _
    repeat' split
    all_goals omega
  rw [w]
  constructor
  · rintro (t|t)
    · omega
    have a : (if g.first = 0 then 0 else if g.first = 1 then i else 1) = i := t 0 _
    have b : (if g.last = 0 then 0 else if g.last = 1 then i else 1) = i := t k _
    repeat' first | split at a | split at b
    all_goals omega
  intro t
  by_cases z : i = 0 ∧ 1 ≤ g.first ∨ i = 1 ∧ g.last ≤ 1 ∨ g.first = g.last
  · exact .inl z
  right
  intro a ha
  have := g.high a ha
  have := g.low a ha
  change (if g.atV a ha = 0 then 0 else if g.atV a ha = 1 then i else 1) = i
  split <;> try split
  all_goals omega

end Transport

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
