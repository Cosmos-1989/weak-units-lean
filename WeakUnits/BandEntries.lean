module
public import WeakUnits.ActualSeams

@[expose] public section

/-! # A nonempty string is determined by its entries with boundaries -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
namespace Band
variable {J : Cat} {W : Wide J} {N : System A.next W}
    {X Y : Shape J} {x : J.Obj} {a : B} {l m u : Nat}

abbrev At (N : System A.next W) (X : Shape J) := Piece (String.layer N X)

abbrev row (s : At N X) (j : Fin X.len) : Piece (N.atShape (X.slot j)) :=
  ⟨_,s.val.cell j⟩

abbrev edge (s : At N X) (k : Nat) (p : k ≤ X.len) : Piece A :=
  ⟨s.wall,s.val.node k p⟩

theorem link (s : At N X) (k : Nat) (p : k+1 < X.len) :
    (row s ⟨k,Nat.lt_of_succ_lt p⟩).tgt = (row s ⟨k+1,p⟩).src := rfl

theorem ext {s t : At N X} (l : 0 < X.len)
    (h : ∀ j, row s j = row t j) : s = t := by
  obtain ⟨a,s⟩ := s
  obtain ⟨b,t⟩ := t
  obtain rfl : a = b := congrArg (fun u => u.wall.wall) (h ⟨0,l⟩)
  apply congrArg (Piece.mk a)
  apply Native.String.ext (N := N) (X := X)
  · intro k v
    cases k with
    | zero => exact eq_of_heq (Piece.mk.inj (congrArg Piece.src (h ⟨0,l⟩))).2
    | succ k => exact eq_of_heq (Piece.mk.inj (congrArg Piece.tgt (h ⟨k,v⟩))).2
  exact fun j => (Piece.mk.inj (h j)).2

theorem multiply {s t u : At N X} (p : Product (String.layer N X) i s t u)
    (j : Fin X.len) : Product (N.atShape (X.slot j)) i (row s j) (row t j) (row u j) := by
  cases p with
  | join p => exact .join (low p _ _ _ _) _ _

theorem rowwise {s t u : At N X} (l : 0 < X.len)
    (h : ∀ j, Product (N.atShape (X.slot j)) i (row s j) (row t j) (row u j))
    (b : i.val < d) : Product (String.layer N X) i s t u := by
  have e := ((h ⟨0,l⟩).faces b).1
  have q : S.P i s.wall t.wall u.wall := by
    have k {x y z : Piece A} (p : Product A i x y z) : S.P i x.wall y.wall z.wall := by
      cases p with | join g => exact g
    exact k e
  let v : At N X := ⟨_,String.mul q s.val t.val⟩
  have p : Product (String.layer N X) i s t v := .join q _ _
  exact (ext l (fun j => (multiply p j).unique (h j))) ▸ p

end Band

end
end WeakUnits.Cells.Plane
