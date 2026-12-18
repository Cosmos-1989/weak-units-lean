module
public import WeakUnits.PaddedSection

@[expose] public section

/-! # Filtration of an ordinal prism by the place of the vertical step -/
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

namespace Prism
open Pasting.Cylinder (const)
open Repetition (Term disk Adequate sub)
variable {T X : Pre (wreath C)} {j : Nat}

def duplicate (n j : Nat) : Arrow (n+1) n where
  atV i _ := if i ≤ j then min i n else i-1
  bound _ _ := by split <;> omega
  mono _ _ _ _ _ := by split <;> split <;> omega

def time (n j : Nat) : Arrow n 1 where
  atV i _ := if i ≤ j then 0 else 1
  bound _ _ := by split <;> omega
  mono _ _ _ _ h := by split <;> split <;> omega

theorem onto (_h : j ≤ n) : Surj (duplicate n j) := by
  intro i
  let k : Vtx (n+1) := ⟨if i.val ≤ j then i.val else i.val+1,by split <;> omega⟩
  exact ⟨k,Fin.ext (by simp only [Ordinal.atVertex,k,duplicate]; split <;> (try split) <;> omega)⟩

theorem add_time (h : j ≤ n) (i : Nat) (v : i ≤ n+1) :
    (duplicate n j).atV i v + (time (n+1) j).atV i v = i := by
  simp only [duplicate,time]
  split <;> omega

def Above (j : Nat) (f : Hom A S) (t : Arrow A.len 1) : Prop :=
  ∀ i h, t.atV i h = 1 → j ≤ f.outer.atV i h

def Left (j : Nat) (f : Hom A S) (t : Arrow A.len 1) : Prop :=
  ∀ i h, t.atV i h = 0 → f.outer.atV i h ≤ j

variable {f : Hom A S} {t : Arrow A.len 1}

theorem Above.pre (a : Above j f t) (g : Hom D A) :
    Above j (mul g f) (g.outer.comp t) := fun _ _ => a _ _

theorem Left.pre (a : Left j f t) (g : Hom D A) :
    Left j (mul g f) (g.outer.comp t) := fun _ _ => a _ _

theorem Above.lower (a : Above (j+1) f t) : Above j f t :=
  fun i h e => Nat.le_of_lt (a i h e)

theorem top (a : Above (S.len+1) f t) : t = const 0 _ := by
  apply Arrow.ext
  intro i hi
  have h := t.bound i hi
  change _ = 0
  apply Classical.byContradiction
  intro e
  exact Nat.not_lt_of_ge (f.outer.bound i hi) (a i hi (by omega))

theorem cover (k : ¬ Above (j+1) f t) : Left j f t := by
  intro i hi w
  apply Nat.le_of_not_gt
  intro l
  apply k
  intro s hs z
  have v : i ≤ s := Nat.le_of_not_gt (fun h =>
    Nat.not_lt_of_ge (t.mono _ _ _ _ (Nat.le_of_lt h)) (by omega))
  exact Nat.le_trans l (f.outer.mono _ _ _ _ v)

theorem diagonal (a : Above (j+1) f t) (l : Left j f t) :
    f.outer.comp (time S.len j) = t := by
  apply Arrow.ext
  intro i h
  change (if f.outer.atV i h ≤ j then 0 else 1) = t.atV i h
  have v := t.bound i h
  have u := a i h
  have w := l i h
  split <;> omega

theorem diagonal_above (f : Hom A S) (j) : Above (j+1) f (f.outer.comp (time S.len j)) := by
  intro i h e
  change (if f.outer.atV i h ≤ j then 0 else 1) = 1 at e
  split at e <;> omega

theorem diagonal_left (f : Hom A S) (j) : Left j f (f.outer.comp (time S.len j)) := by
  intro i h e
  change (if f.outer.atV i h ≤ j then 0 else 1) = 0 at e
  split at e <;> omega

end Prism
end
end Unital

end Positive
end WeakUnits.Theta
