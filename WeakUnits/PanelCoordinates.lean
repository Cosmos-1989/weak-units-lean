module
public import WeakUnits.PanelIntervals

@[expose] public section

/-! # Horizontal coordinates on presentations and invariance under active arrows -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.String
open Band
namespace Panel
variable {G : U.Ends → Type} {X Y Z : Profile 2} {P : Profile 1} {l m u : Nat}

variable (D : Widths U)

def coord (s : Label G X) (l : Nat) (p : l ≤ X.outer.len) : Nat :=
  if g : 0 < l then D.len (slice s g p).src else 0

theorem zero (s : Label G X) : coord D s 0 (Nat.zero_le _) = 0 := rfl

theorem at_pos (s : Label G X) (b : 0 < l) (p : l ≤ X.outer.len) :
    coord D s l p = D.len (slice s b p).src := dite_eq_left b

theorem last_coord (s : Label G X) :
    coord D s X.outer.len (Nat.le_refl _) = D.len (product s).src :=
  at_pos D s X.positive _

theorem distance (s : Label G X) (p : l < u) (w : u ≤ X.outer.len) :
    coord D s u w = coord D s l (Nat.le_trans (Nat.le_of_lt p) w) + D.len (slice s p w).src := by
  rcases Nat.eq_zero_or_pos l with rfl|h
  · rw [zero,Nat.zero_add, at_pos D s p]
  rw [at_pos D s h,at_pos D s (Nat.lt_trans h p)]
  exact D.add (interval s h p w).horizontal.1

theorem row_dist (s : Label G X) (j : Fin X.outer.len) :
    coord D s (j.val+1) j.isLt = coord D s j.val (Nat.le_of_lt j.isLt) +
      Band.width D (X.slot j).positive (row s j) := by
  rw [distance D s (Nat.lt_succ_self _),one s j]
  rfl

theorem inc (s : Label G X) {a : l ≤ X.outer.len} {b : u ≤ X.outer.len} (t : l < u) :
    coord D s l a < coord D s u b := by
  rw [distance D s t]
  exact Nat.lt_add_of_pos_right (D.pos _)

theorem injective (s : Label G X) {a : l ≤ X.outer.len} {b : u ≤ X.outer.len}
    (t : coord D s l a = coord D s u b) : l = u :=
  Nat.le_antisymm (Nat.le_of_not_gt fun w => (Nat.ne_of_lt (inc D s w)) t.symm)
    (Nat.le_of_not_gt fun w => (Nat.ne_of_lt (inc D s w)) t)

theorem coord_eq (s : Label G X) {a : l ≤ X.outer.len} {b : u ≤ X.outer.len}
    (t : l = u) : coord D s l a = coord D s u b := by subst l; rfl

theorem natural (f : (theta 2).hom X.shape Y.shape) (v : (site 2).has f)
    (t : (Support.thetaSystem 2).active f) (s : Label G Y) (l) (w : l ≤ X.outer.len) :
    coord D (restrict (X := X) (Y := Y) f v s) l w =
      coord D s _ ((Theta.Hom.outer f).bound l w) := by
  rcases Nat.eq_zero_or_pos l with rfl|p
  · exact coord_eq D s (l := 0) (a := Nat.zero_le _) t.1.1.symm
  rw [distance D _ p,zero,Nat.zero_add,along _ _ t]
  have e := distance D s (v.1 _ _ (Nat.zero_le _) w p) ((Theta.Hom.outer f).bound l w)
  have e₀ := coord_eq D s (a := (Theta.Hom.outer f).bound 0 (Nat.zero_le _)) (b := Nat.zero_le _) t.1.1
  rw [e,e₀,zero]
  exact (Nat.zero_add _).symm

end Panel

end
end WeakUnits.Cells.Plane
