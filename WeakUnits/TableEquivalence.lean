module
public import WeakUnits.CategoryOfTables

@[expose] public section

/-! # An isomorphism on the punctured presentation category, including all arrows -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

open Native.String
variable {p : Alphabet.Word (FreeSource.two G)}

open Native.Diagram Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (Presentation presentations)

theorem decode_encode (D : Widths U) (p : Alphabet.Word (FreeSource.two G)) :
    Bar.seq (decode D p) (encode p) = Bar.ident (tableCategory (readDisk p)) := by
  have e (a : Table (readDisk p)) : read ((decode D p).obj a) = a :=
    (read_onto (p := p) a).choose_spec
  apply Bar.fun_ext e
  intro x y f
  have aux {a b u v : Table (readDisk p)} (i : a = u) (j : b = v)
      (g : PLift (Tiling.Refines a b)) (k : PLift (Tiling.Refines u v)) : HEq g k := by
    cases i; cases j
    exact heq_of_eq (Subsingleton.elim g k)
  exact aux (e x) (e y) _ _

theorem complete_read (D : Widths U) (p : Alphabet.Word (FreeSource.two G)) :
    Bar.seq (Picture.toActual p) (Picture.ofActual p) = Bar.ident (Picture.category p) :=
  picture_ext D p _ (fun v => Subst.Lifts.read_actual v)

def toTables (p : Alphabet.Word (FreeSource.two G)) :=
  Bar.seq (Picture.ofActual p) (encode p)

def fromTables (D : Widths U) (p : Alphabet.Word (FreeSource.two G)) :=
  Bar.seq (decode D p) (Picture.toActual p)

theorem to_from (D : Widths U) (p : Alphabet.Word (FreeSource.two G)) :
    Bar.seq (toTables p) (fromTables D p) = Bar.ident (presentations p) := by
  change Bar.seq (Bar.seq (Picture.ofActual p) (Bar.seq (encode p) (decode D p)))
    (Picture.toActual p) = _
  rw [encode_decode]
  exact Picture.read_actual_inv p

theorem from_to (D : Widths U) (p : Alphabet.Word (FreeSource.two G)) :
    Bar.seq (fromTables D p) (toTables p) = Bar.ident (tableCategory (readDisk p)) := by
  change Bar.seq (Bar.seq (decode D p) (Bar.seq (Picture.toActual p) (Picture.ofActual p)))
    (encode p) = _
  rw [complete_read D]
  exact decode_encode D p

end
end WeakUnits.Cells.Plane.Tiling
