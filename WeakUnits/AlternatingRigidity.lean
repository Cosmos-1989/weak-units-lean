module
public import WeakUnits.PinnedOuterHorn

@[expose] public section

/-! # Rigidity of a binary string meeting every positive vertex -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}
namespace Alternating
variable {d j : Nat}

def alt (m) : Hom (row m) walking where
  app s i := ⟨(s.app i).val % 2,by omega⟩
  nat _ _ _ := rfl

abbrev Same (s : Delta n m) (t : Delta n k) :=
  ∀ i, (s.app i).val % 2 = (t.app i).val % 2

variable {s : Delta n m} {t : Delta n k}

theorem step (e : Same s t) {i j} (v : (s.app i).val+1 = (s.app j).val) :
    (t.app i).val < (t.app j).val := by
  have d : i ≤ j := by
    apply Classical.byContradiction
    intro h
    have := s.mono j i (by omega)
    omega
  have := t.mono i j d
  have a := e i
  have b := e j
  omega

theorem lower (h : Full s) (e : Same s t) (i) :
    (s.app i).val ≤ (t.app i).val := by
  suffices ∀ a (j), (s.app j).val = a → a ≤ (t.app j).val from this _ _ rfl
  intro a
  induction a with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ a ih =>
    intro j w
    by_cases d : a = 0
    · have := e j
      omega
    obtain ⟨b,z⟩ := h ⟨a,by omega⟩ (show 0 < a by omega)
    have y : (s.app b).val = a := congrArg Fin.val z
    have p := ih b y
    have q := step e (i := b) (j := j) (by omega)
    omega

theorem upper (h : Full s) (e : Same s t) (i) :
    m - (s.app i).val ≤ k - (t.app i).val := by
  suffices ∀ a (j), m - (s.app j).val = a → a ≤ k - (t.app j).val from this _ _ rfl
  intro a
  induction a with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ a ih =>
    intro j w
    obtain ⟨b,z⟩ := h ⟨(s.app j).val+1,by omega⟩ (show 0 < (s.app j).val+1 by omega)
    have y : (s.app b).val = (s.app j).val+1 := congrArg Fin.val z
    have p := ih b (by omega)
    have q := step e (i := j) (j := b) y.symm
    omega

theorem rigid {t : Delta n m} (h : Full s) (e : Same s t) : s = t := by
  apply Delta.ext
  intro i
  have := lower h e i
  have := upper h e i
  omega

theorem bound (h : Full s) (e : Same s t) : m ≤ k := by
  have := lower h e 0
  have := upper h e 0
  omega

end Alternating

end Pin

end MG

end
end WeakUnits.Rezk.Kan
