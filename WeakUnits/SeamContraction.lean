module
public import WeakUnits.PanelCategory

@[expose] public section

/-! # Contracting all presentations of a horizontally decomposable word -/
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

open Native.Diagram Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (Presentation presentations)
variable {p : Alphabet.Word (FreeSource.two G)}

namespace Picture
variable (D : Widths U) {a b : Tile G}

def Visible (D : Widths U) (k : Nat) (x : Picture p) := Sees D k x.label

def reflection (q : H a b (readDisk p)) (x : Picture p) :
    Bar.Reflection (J := category p) (Visible D (D.len a.src)) x := by
  let s := Classical.choice (first_seam D (s := x.label) (x.value.symm ▸ q))
  exact ⟨⟨_,s.large,s.label,s.enter.product_eq.symm.trans x.value⟩,s.visible,s.enter,
    fun {_} w f => s.extend w f,fun {_} _ {_ _} e => s.unique e⟩

abbrev globe (p : Alphabet.Word (FreeSource.two G)) : Label G (Profile.disk 2) :=
  ⟨PUnit.unit,p⟩

theorem globe_value (p : Alphabet.Word (FreeSource.two G)) :
    product (globe p) = readDisk p :=
  congrArg readDisk (total_disk (N := FreeSource.two G) p)

def from_globe (x : Picture p) : Ref (globe p) x.label where
  map := x.shape.arrow
  pos := x.shape.pos
  act := x.shape.active
  eq := congrArg (Piece.mk PUnit.unit (A := String.layer (vertical G) (Profile.disk 2).outer))
    (read_inj x.value)

theorem unique_globe (x : Picture p) (f g : Ref (globe p) x.label) : f = g :=
  Ref.ext (thetaGlobeActiveEq 2 (topGlobe 2).globe f.act g.act)

def contract (q : H a b (readDisk p)) : Bar.Contracts (category p) := by
  let s := Classical.choice (first_seam D (s := globe p) ((globe_value p).symm ▸ q))
  let y : Picture p := ⟨_,s.large,s.label,s.enter.product_eq.symm.trans (globe_value p)⟩
  refine Bar.Reflection.contracts (reflection D q) y ?_ ?_
  · exact fun x w => (s.extend w (from_globe x)).choose
  · exact fun x _ _ _ => s.unique (unique_globe x _ _)

include D in
theorem contracts (q : H a b (readDisk p)) :
    Nonempty (Bar.Contracts (presentations p)) :=
  retract (contract D q)

end Picture

end Panel

end
end WeakUnits.Cells.Plane
