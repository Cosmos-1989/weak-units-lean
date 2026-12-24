module
public import WeakUnits.VerticalStages

@[expose] public section

/-! # Cutting immediately before or after the first marked generator -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {G : U.Ends → Type} {x y z t r s u v a b c f g l m : Tile G}

open Band

namespace Focus
open Stage

abbrev Pair (G : U.Ends → Type) := Stage G × Stage G
def lost (G : U.Ends → Type) : Pair G := (failed,failed)

def base (after : Bool) (x : Tile G) : Pair G :=
  if after then (cell x,blank) else (blank,cell x)

def grow (n : Nat) (x y : Tile G) (a b : Pair G) : Pair G :=
  if n = 0 then (mul (cell x) b.1,b.2) else (a.1,mul a.2 (cell y))

theorem blank_pair (n : Nat) (x y : Tile G) :
    grow n x y (lost G) (lost G) = lost G := by
  unfold grow
  split <;> rfl

theorem associative (p : Vt x y u) (q : Vt y z v) (m n : Nat) (a b c : Pair G) :
    grow (m+n) u z (grow m x y a b) c = grow m x v a (grow n y z b c) := by
  by_cases i : m = 0
  · subst m
    by_cases j : n = 0
    · simp only [grow,Nat.zero_add,j,ite_true,← Stage.assoc,Stage.down p]
    simp only [grow,Nat.zero_add,j,ite_true,ite_false]
  have k : m+n ≠ 0 := by omega
  simp only [grow,i,k,ite_false,Stage.assoc,Stage.down q]

def Valid (x : Tile G) (a : Pair G) : Prop := mul a.1 a.2 = cell x

theorem valid_base (after : Bool) (x : Tile G) : Valid x (base after x) := by
  cases after <;> rfl

variable {a b : Pair G}

theorem valid_left (p : Vt x y z) {n : Nat} (h : n ≠ 0) (e : Valid x a) :
    Valid z (grow n x y a b) := by
  unfold Valid at *
  simp only [grow,h,ite_false,← Stage.assoc,e,Stage.down p]

theorem valid_right (p : Vt x y z) (e : Valid y b) :
    Valid z (grow 0 x y a b) := by
  unfold Valid at *
  simp only [grow,ite_true,Stage.assoc,e,Stage.down p]

end Focus

end
end WeakUnits.Cells.Plane
