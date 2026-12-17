module
public import WeakUnits.IntervalLimit

@[expose] public section

/-! # Positions in an interval, the ambient coordinates and their endpoints -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

noncomputable section
open Support.Ordinal
variable {a b c : (Intervals F S).Obj} {i : Fin (S.len+1)} {j : Fin S.len}

def atV (u : Arrow m n) (i : Fin (m+1)) : Fin (n+1) :=
  ⟨u.atV i.val (Nat.le_of_lt_succ i.isLt),Nat.lt_succ_of_le (u.bound _ _)⟩

theorem atV_comp (u : Arrow k m) (v : Arrow m n) (i : Fin (k+1)) :
    atV v (atV u i) = atV (u.comp v) i := rfl

theorem atV_inj {u : Arrow m n} (h : Inert u) : Function.Injective (atV u) :=
  fun {_ _} e => Fin.ext ((increasing h).mono (congrArg Fin.val e))

def outer (a : (Intervals F S).Obj) : Arrow a.val.src.1 S.len := Hom.outer a.val.arrow

theorem interval (a : (Intervals F S).Obj) : Inert (outer a) := a.property

def contains (i : Fin (S.len+1)) (a : (Intervals F S).Obj) :=
  ∃ l, atV (outer a) l = i

def crosses (j : Fin S.len) (a : (Intervals F S).Obj) :=
  ∃ k, Cross (outer a) k j

def loc (h : contains i a) : Fin (a.val.src.1+1) := h.choose
def col (h : crosses j a) : Fin a.val.src.1 := h.choose

theorem lookup (h : contains i a) : atV (outer a) (loc h) = i := h.choose_spec
theorem hit (h : crosses j a) : Cross (outer a) (col h) j := h.choose_spec

theorem at_left {u : Arrow m n} (g : Inert u) {k j} (h : Cross u k j) :
    atV u k.castSucc = j.castSucc := by
  apply Fin.ext
  exact (g _ _).trans (pos g h).symm

theorem at_right {u : Arrow m n} (g : Inert u) {k j} (h : Cross u k j) :
    atV u k.succ = j.succ := by
  apply Fin.ext
  exact (g _ _).trans (congrArg Nat.succ (pos g h).symm)

theorem contains_start (h : crosses j a) : contains j.castSucc a :=
  ⟨_,at_left (interval _) (hit h)⟩

theorem contains_end (h : crosses j a) : contains j.succ a :=
  ⟨_,at_right (interval _) (hit h)⟩

theorem start_loc (h : crosses j a) : loc (contains_start h) = (col h).castSucc :=
  atV_inj (interval a) ((lookup _).trans (at_left (interval _) (hit h)).symm)

theorem end_loc (h : crosses j a) : loc (contains_end h) = (col h).succ :=
  atV_inj (interval a) ((lookup _).trans (at_right (interval _) (hit h)).symm)

end
end Rect
end Positive
end WeakUnits.Theta
