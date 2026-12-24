module
public import WeakUnits.SingleBranch

@[expose] public section

/-! # Coordinates of refinements of labelled vertical strings -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
namespace Band
variable {J : Cat} {W : Wide J} {N : System A.next W}
    {Y : Shape J} {x : J.Obj} {a : B} {l m u : Nat}


variable {G : U.Ends → Type} {X : (theta 1).Obj}

variable {P Q R : Profile 1} {s : Strip G P.shape} {t : Strip G Q.shape}

open Insertion
open Interval
variable {i : Fin P.outer.len} {k : Nat} {W : Weight G} {b : Bool}

def Shows (k : Nat) (s : Strip G X) := ∃ j, ∃ w : j ≤ Shape.len X, level s j w = k

theorem by_index (s : Strip G X) {a : l ≤ Shape.len X} {c : u ≤ Shape.len X} (p : l = u) :
    level s l a = level s u c := by cases p; rfl

theorem reflect_level (s : Strip G X) {a : l ≤ Shape.len X} {b : u ≤ Shape.len X}
    (p : level s l a < level s u b) : l < u := by
  apply Nat.lt_of_not_ge
  intro g
  rcases Nat.eq_or_lt_of_le g with rfl|q
  · exact Nat.lt_irrefl _ p
  exact Nat.lt_asymm p (level_strict s q)

theorem row_level (s : Strip G X) (i : Fin (Shape.len X)) :
    level s (i.val+1) i.isLt = level s i.val (Nat.le_of_lt i.isLt) + area (boxes s i) := by
  rw [rise s (Nat.lt_succ_self i.val) i.isLt,portion_one]

theorem end_level (s : Strip G P.shape) :
    level s P.outer.len (Nat.le_refl _) = area (result P s) := dite_eq_left P.positive

theorem Refines.total (f : Refines P Q s t) : result P s = result Q t :=
  (Panel.col_product P s).symm.trans (((Panel.from_string f).product_eq).trans (Panel.col_product Q t))

theorem Refines.shows (f : Refines P Q s t) (e : Shows k s) : Shows k t := by
  obtain ⟨i,w,h⟩ := e
  exact ⟨_,f.arrow.bound _ w,(f.coordinate i w).symm.trans h⟩

theorem Refines.of_result (x : Tile G) (e : result Q t = x) :
    Nonempty (Refines (Profile.disk 1) Q (Panel.lineOf x) t) := by
  apply Refines.from_blocks (P := Profile.disk 1) (Q := Q) (s := Panel.lineOf x) (t := t)
    (Theta.Hom.outer Q.arrow) Q.pos.1 Q.active.1
  subst x
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have e (i j : Nat) (q : i < j) (w : j ≤ Q.outer.len) (a : i = 0) (c : j = Q.outer.len) :
      portion t q w = result Q t := by subst i; subst j; rfl
  exact (e _ _ _ _ Q.active.1.1 Q.active.1.2).symm

end Band

end
end WeakUnits.Cells.Plane
