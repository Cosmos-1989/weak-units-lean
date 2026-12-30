module
public import WeakUnits.TableDichotomy
public import WeakUnits.HorizontalLemma

@[expose] public section

/-! # From the table order to actual height-two presentations -/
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

def tableCategory (x : Tile G) : Ordinary.Category.{0,0} where
  Obj := Table x
  Hom a b := PLift (Tiling.Refines a b)
  one a := ⟨refl a⟩
  mul f g := ⟨trans f.down g.down⟩
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl

def encode (p : Alphabet.Word (FreeSource.two G)) :
    Ordinary.Fun (Picture.category p) (tableCategory (readDisk p)) where
  obj := read
  map f := ⟨(refines_iff _ _).mpr ⟨f⟩⟩
  one _ := rfl
  mul _ _ := rfl

def decode (D : Widths U) (p : Alphabet.Word (FreeSource.two G)) :
    Ordinary.Fun (tableCategory (readDisk p)) (Picture.category p) where
  obj a := (read_onto (p := p) a).choose
  map := by
    intro a b f
    apply Classical.choice
    apply (refines_iff _ _).mp
    rw [(read_onto (p := p) a).choose_spec,(read_onto (p := p) b).choose_spec]
    exact f.down
  one _ := thin D _ _
  mul _ _ := thin D _ _

theorem picture_ext (D : Widths U) (p : Alphabet.Word (FreeSource.two G))
    (F : Ordinary.Fun (Picture.category p) (Picture.category p))
    (e : ∀ a, F.obj a = a) : F = Bar.ident (Picture.category p) := by
  apply Bar.fun_ext e
  intro x y f
  have aux {a b c d : Picture p} (i : a = c) (j : b = d)
      (g : (Picture.category p).Hom a b) (k : (Picture.category p).Hom c d) : HEq g k := by
    cases i; cases j
    exact heq_of_eq (thin D g k)
  exact aux (e x) (e y) _ _

theorem encode_decode (D : Widths U) (p : Alphabet.Word (FreeSource.two G)) :
    Bar.seq (encode p) (decode D p) = Bar.ident (Picture.category p) :=
  picture_ext D p _ (fun a => read_injective (read_onto (p := p) (read a)).choose_spec)

end
end WeakUnits.Cells.Plane.Tiling
