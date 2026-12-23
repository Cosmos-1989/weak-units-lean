module
public import WeakUnits.DoubleColumn

@[expose] public section

/-! # Reading a duplicated column as two successive labelled intervals -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
namespace Band
variable {J : Cat} {W : Wide J} {N : System A.next W}
    {X Y : Shape J} {x : J.Obj} {a : B} {l m u : Nat}


open Insertion
variable {i : Fin X.len} {s : At N X} {t : At N (twice X i)} {h : d < 4}

def pull (h : d < 4) (f : Theta.Hom X Y) (p : W.step.has f) (s : At N Y) : At N X :=
  ⟨_,s.val.along h f p⟩

abbrev merge (h : d < 4) (i : Fin X.len) (t : At N (twice X i)) : At N X :=
  pull h (diagonal i) (positive i) t

def part (t : At N (twice X i)) (j : Fin X.len) (k : Fin (X.len+1))
    (e : Cross (skipAt i) j k) : Piece (N.atShape (X.slot j)) :=
  ⟨_,t.val.entry k ⟨_,(positive (W := W) (X := X) i).2 j k e⟩⟩

theorem same_part (t : At N (twice X i)) (k : Fin (X.len+1)) :
    part t (copyOf i k) k (copied i k) = row t k :=
  congrArg (Piece.mk _ (A := N.atShape ((twice X i).slot k))) (N.unit (t.val.cell k))

def front (i : Fin X.len) : Fin (X.len+1) := i.castSucc
def back (i : Fin X.len) : Fin (X.len+1) := i.succ

theorem front_in (i : Fin X.len) : Cross (skipAt i) i (front i) := by
  simp only [Cross,skip_value,front,Fin.val_castSucc]
  split <;> split <;> omega

theorem back_in (i : Fin X.len) : Cross (skipAt i) i (back i) := by
  simp only [Cross,skip_value,back,Fin.val_succ]
  split <;> split <;> omega

abbrev before (t : At N (twice X i)) := part t i (front i) (front_in i)
abbrev after (t : At N (twice X i)) := part t i (back i) (back_in i)

theorem join_parts (h : d < 4) (t : At N (twice X i)) :
    Product (N.atShape (X.slot i)) ⟨d,h⟩ (before t) (after t) (row (merge h i t) i) := by
  let p := positive (X := X) (W := W) i
  have l : (diagonal i).outer.atV i.val (Nat.le_of_lt i.isLt) = i.val :=
    ite_eq_left (Nat.le_refl _)
  have u : (diagonal i).outer.atV (i.val+1) i.isLt = i.val+2 :=
    ite_eq_right (Nat.not_succ_le_self _)
  have read (a b : Nat) (v : a < b) (w : b ≤ (twice X i).len)
      (e : Native.String.Pick W (twice X i) (X.slot i) a b)
      (r : a = i.val) (q : b = i.val+2) :
      ∃ x y, Product (N.atShape (X.slot i)) ⟨d,h⟩
        x y ⟨_,t.val.read h a b v w e⟩ ∧
        x = ⟨_,t.val.entry (front i) (e _ (by subst a; exact Nat.le_refl _) (by subst b; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)))⟩ ∧
        y = ⟨_,t.val.entry (back i) (e _ (by subst a; exact Nat.le_succ _) (by subst b; exact Nat.lt_succ_self _))⟩ := by
    subst a b
    rw (config := {transparency := .default}) [Native.String.snoc _ _ (Nat.lt_succ_self i.val), Native.String.singleton]
    exact ⟨_,_,.join (high h _ _ _) _ _,rfl,rfl⟩
  obtain ⟨_,_,t,rfl,rfl⟩ := read _ _ (p.1.step i) ((diagonal i).outer.bound _ i.isLt)
    (Native.String.picked _ p i) l u
  exact t

end Band

end
end WeakUnits.Cells.Plane
