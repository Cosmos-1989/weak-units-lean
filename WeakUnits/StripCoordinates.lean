module
public import WeakUnits.SeamContraction
public import WeakUnits.OrdinalNerve

@[expose] public section

/-! # The position of a vertical cut is recovered from the positive box count -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Interval
namespace Band
variable {J : Cat} {W : Wide J} {N : System A.next W}
    {Y : Shape J} {x : J.Obj} {a : B} {l m u : Nat}


variable {G : U.Ends → Type} {X : (theta 1).Obj}

variable {P Q R : Profile 1} {s : Strip G P.shape} {t : Strip G Q.shape}

def area (x : Tile G) := (Arity.freeArity U.next G).count x.val
theorem area_pos (x : Tile G) : 0 < area x := (Arity.freeArity U.next G).pos x.val
theorem area_add (p q x : Tile G) (h : Vt p q x) : area x = area p + area q :=
  h.count (Arity.freeArity U.next G)

def coarsen (f : Pasting.Arrow (Shape.len X) (Shape.len P.shape)) (h : Increasing f)
    (s : Strip G P.shape) : Strip G X :=
  pull (by decide) (OrdinalShape.map X P.shape f) ⟨h,fun _ _ _ => trivial⟩ s

theorem read_coarsen (f : Pasting.Arrow Q.outer.len P.outer.len) (h : Increasing f)
    (s : Strip G P.shape) (p : l < u) (w : u ≤ Q.outer.len) :
    portion (coarsen (P := P) (X := Q.shape) f h s) p w =
      portion s (h _ _ (Nat.le_trans (Nat.le_of_lt p) w) w p) (f.bound _ w) := by
  apply congrArg (Piece.mk _)
  refine Native.String.along_read (N := last G) (by decide)
    (OrdinalShape.map Q.shape P.shape f) ⟨h,fun _ _ _ => trivial⟩ s.val p w
    (selected Q.shape _ _) (selected P.shape _ _) ?_
  intro j l m k a b c
  rfl

def level (s : Strip G X) (k) (w : k ≤ Shape.len X) :=
  if b : 0 < k then area (portion s b w) else 0

theorem rise (s : Strip G X) (p : l < u) (w : u ≤ Shape.len X) :
    level s u w = level s l (Nat.le_trans (Nat.le_of_lt p) w) + area (portion s p w) := by
  rcases Nat.eq_zero_or_pos l with rfl|v
  · rw [level,dite_eq_left p]
    exact (Nat.zero_add _).symm
  rw [level,dite_eq_left (Nat.lt_trans v p),level,dite_eq_left v]
  exact area_add _ _ _ (portion_split s v p w)

theorem level_strict (s : Strip G X) {a : l ≤ Shape.len X} {b : u ≤ Shape.len X} (p : l < u) :
    level s l a < level s u b :=
  Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (area_pos _)) (rise s p b).symm

theorem level_injective (s : Strip G X) {a : l ≤ Shape.len X} {b : u ≤ Shape.len X}
    (p : level s l a = level s u b) : l = u :=
  Nat.le_antisymm (Nat.le_of_not_gt fun w => Nat.ne_of_lt (level_strict s w) p.symm)
    (Nat.le_of_not_gt fun w => Nat.ne_of_lt (level_strict s w) p)

end Band

end
end WeakUnits.Cells.Plane
