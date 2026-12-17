module
public import WeakUnits.RunProfile

@[expose] public section

/-! # Uniqueness of the run boundaries in the presence of empty source strings -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

namespace Runs
variable {l : Nat} {f : Arrow m n} {r : Arrow k n} {u : Arrow m k}

variable {A : Fin m → Type}

def Expanded (p : Profile (u.comp r) A) (t : Profile u A) : Prop :=
  ∀ i j k (a : Cross u i j) (b : Cross r j k), p i k (compose_cross a b) = t i j a

def Separated (t : Profile u A) : Prop :=
  ∀ i j l (a : Cross u i j) (b : Cross u i l), j.val+1 = l.val → t i j a ≠ t i l b

theorem atV_eq {i j hi hj} (f : Arrow m n) (e : i = j) :
    f.atV i hi = f.atV j hj := by cases e; rfl

theorem border {j l : Fin k} (h : Increasing r) (d : j.val+1 = l.val) :
    ∃ v w, Cross r j v ∧ Cross r l w ∧ v.val+1 = w.val ∧ w.val = r.atV _ (Nat.le_of_lt l.isLt) := by
  have step := h.step j
  have t : r.atV (j.val+1) j.isLt = r.atV l.val (Nat.le_of_lt l.isLt) :=
    atV_eq r d
  let c := r.atV l.val (Nat.le_of_lt l.isLt)
  have s : r.atV _ (Nat.le_of_lt j.isLt) < c := Nat.lt_of_lt_of_eq step t
  have z : c < n := Nat.lt_of_lt_of_le (h.step l) (r.bound _ _)
  exact ⟨⟨c-1,by omega⟩,⟨c,z⟩,⟨by dsimp; omega,by dsimp; omega⟩,
    ⟨Nat.le_refl _,h.step l⟩,Nat.sub_add_cancel (by omega),rfl⟩

variable {p : Profile (u.comp r) A} {t : Profile u A}

theorem separated (h : Increasing r) (e : Expanded p t)
    (q : ∀ a, Occurs r a ↔ Mark p a) : Separated t := by
  intro i j l a b d
  obtain ⟨v,w,x,y,g,k⟩ := border h d
  have s := compose_cross a x
  have z := compose_cross b y
  have ne := skips (u.comp r) i (a := w.val)
    (Nat.lt_of_le_of_lt s.1 (Nat.lt_of_succ_le (Nat.le_of_eq g))) z.2
  rcases (q w.val).mp (k.symm ▸ occurs r _ (Nat.le_of_lt l.isLt)) with m|m
  · exact (ne m).elim
  obtain ⟨i',v',w',x',y',g',k',l'⟩ := m
  obtain rfl := Fin.ext k'
  obtain rfl := Fin.ext (Nat.succ.inj (g'.trans g.symm))
  obtain rfl := same_slot x' s
  exact fun eq => l' ((e _ _ _ a x).trans (eq.trans (e _ _ _ b y).symm))

end Runs
end Positive
end WeakUnits.Theta
