module
public import WeakUnits.SplitColumn

@[expose] public section

/-! # Total cells and the top-globe labels of pure two-diagrams -/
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

abbrev Label (G : U.Ends → Type) (X : Profile 2) := At (vertical G) X.outer
abbrev Star (G : U.Ends → Type) := At (vertical G) (susp (topGlobe 1).obj)
abbrev Line (G : U.Ends → Type) := Strip G (topGlobe 1).obj

def cellOf (s : Line G) : Tile G := boxes s (0 : Fin 1)
def lineOf (x : Tile G) : Line G := ⟨_,bead (N := last G) x.val⟩

theorem line_cell (s : Line G) : lineOf (cellOf s) = s := by
  apply Band.ext (Nat.zero_lt_one)
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

def atTop (x : Tile G) : Star G := ⟨_,bead (N := vertical G) (lineOf x).val⟩
def topCell (s : Star G) : Tile G := cellOf (row s (0 : Fin 1))

theorem recover (s : Star G) : atTop (topCell s) = s := by
  apply Band.ext Nat.zero_lt_one
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact line_cell (G := G) (row s (0 : Fin 1))

theorem top_inj : Function.Injective (topCell (G := G)) :=
  fun x y e => (recover x).symm.trans ((congrArg atTop e).trans (recover y))

def disk (x : Tile G) : Alphabet.Word (FreeSource.two G) := (atTop x).val

def readDisk (p : Alphabet.Word (FreeSource.two G)) : Tile G := topCell ⟨PUnit.unit,p⟩

theorem disk_read (p : Alphabet.Word (FreeSource.two G)) : disk (readDisk p) = p :=
  eq_of_heq (Piece.mk.inj (recover (G := G) ⟨PUnit.unit,p⟩)).2

theorem read_inj : Function.Injective (readDisk (G := G)) :=
  fun x y e => (disk_read x).symm.trans ((congrArg disk e).trans (disk_read y))

def product (s : Label G X) : Tile G := readDisk (total (FreeSource.two G) X s.val)

def restrict (f : (theta 2).hom X.shape Y.shape) (p : (site 2).has f)
    (s : Label G Y) : Label G X := Band.pull (by decide) f p s

theorem active (f : (theta 2).hom X.shape Y.shape) (p : (site 2).has f)
    (q : (Support.thetaSystem 2).active f) (s : Label G Y) :
    product (restrict (X := X) (Y := Y) f p s) = product s :=
  congrArg readDisk (total_active (N := FreeSource.two G) (P := X) (Q := Y) f p q s.val)

end Panel

end
end WeakUnits.Cells.Plane
