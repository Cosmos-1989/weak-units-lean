module
public import WeakUnits.SquareAlphabet

@[expose] public section

/-! # All four interchange computations in the typed positive quotient -/

namespace WeakUnits.Cells.Plane.SquareExample
open Native Band
noncomputable section

attribute [local instance] four_positive

def cut : Bool → Point
  | false => 1
  | true => 2

def Chead : (i : Bool) → Disk (a 0) (a (cut i))
  | false => gen (.C 0)
  | true => stack (gen (.C 0)) (gen (.C 1))

def Ctail : (i : Bool) → Disk (a (cut i)) (a 3)
  | false => stack (gen (.C 1)) (gen (.C 2))
  | true => gen (.C 2)

def Call := stack (Chead false) (Ctail false)

theorem Cfactor (i : Bool) :
    Vt (piece (Chead i)) (piece (Ctail i)) (piece Call) := by
  cases i
  · exact down _ _
  exact (down (gen (.C 0)) (gen (.C 1))).unassoc (down (gen (.C 1)) (gen (.C 2)))
    (down (Chead false) (Ctail false))

def Bhead : (i : Bool) → Disk (c 0) (c (cut i))
  | false => gen (.B 0)
  | true => stack (gen (.B 0)) (gen (.B 1))

def Btail : (i : Bool) → Disk (c (cut i)) (c 3)
  | false => stack (gen (.B 1)) (gen (.B 2))
  | true => gen (.B 2)

def Ball := stack (Bhead false) (Btail false)

theorem Bfactor (i : Bool) :
    Vt (piece (Bhead i)) (piece (Btail i)) (piece Ball) := by
  cases i
  · exact down _ _
  exact (down (gen (.B 0)) (gen (.B 1))).unassoc (down (gen (.B 1)) (gen (.B 2)))
    (down (Bhead false) (Btail false))

def A := gen Box.A
def J := gen Box.J
def D := gen Box.D

def first (k : Bool) := piece (tensor A (Bhead k))
def middle (i k : Bool) := piece (tensor (tensor (Chead i) J) (Btail k))
def last (i : Bool) := piece (tensor (Ctail i) D)

def upper (i : Bool) := piece (tensor (stack A (tensor (Chead i) J)) Ball)
def lower (k : Bool) := piece (tensor Call (stack (tensor J (Btail k)) D))

theorem upper_product (i k : Bool) : Vt (first k) (middle i k) (upper i) :=
  (down A (tensor (Chead i) J)).interchange (by decide) (Bfactor k)
    (across _ _) (across _ _) (across _ _)

theorem lower_product (i k : Bool) : Vt (middle i k) (last i) (lower k) :=
  (Cfactor i).interchange (by decide) (down (tensor J (Btail k)) D)
    (across _ _) ((across (Chead i) J).assoc (across _ (Btail k)) (across J (Btail k)))
    (across _ _)

theorem fits : (upper false).tgt = (last false).src := by
  apply congrArg (Piece.mk (A := paths) (ends 0 3))
  exact paths.laws.1 (high (A := objects Point) (a := .unit) (by decide) (0 : Point) (1 : Point) (2 : Point))
    (high (A := objects Point) (a := .unit) (by decide) (0 : Point) (2 : Point) (3 : Point))
    (high (A := objects Point) (a := .unit) (by decide) (1 : Point) (2 : Point) (3 : Point))
    (high (A := objects Point) (a := .unit) (by decide) (0 : Point) (1 : Point) (3 : Point))
    (a (cut false)) (b true) (c 3)

def word : Word := Classical.choose (Product.down fits)

theorem left (k : Bool) : Vt (first k) (lower k) word :=
  (upper_product false k).assoc (Classical.choose_spec (Product.down fits)) (lower_product false k)

theorem right (i : Bool) : Vt (upper i) (last i) word :=
  (upper_product i false).unassoc (lower_product i false) (left false)

end
end WeakUnits.Cells.Plane.SquareExample
