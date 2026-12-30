module
public import WeakUnits.NaturalTranslations
public import WeakUnits.DefinitionSeven

@[expose] public section

/-! # A single map of realized hom presheaves representing composition -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)

abbrev H (U : Tower w A.next n) (x y : A.X a) := U.real (bd x y)

def division (D : Binary h U a) (x y z : A.X a) :
    RealizedProduct.Inverse (((D.fst x y z).action ()).pair ((D.snd x y z).action ())) :=
  RealizedProduct.inverse (Realization.complete _).fibrant.injective
    (Assembly.binary_complete (Realization.complete _) (Realization.complete _)).fibrant.injective
    (D.comparison x y z)

def multiply (D : Binary h U a) (x y z : A.X a) :
    Transform ((H U x y).prod (H U y z)) (H U x z) :=
  RealizedProduct.multiplication (division D x y z) ((D.out x y z).action ())

theorem strict_map (x y z : A.X a) :
    let j := ((D.fst x y z).action ()).pair ((D.snd x y z).action ())
    let r := (D.out x y z).action ()
    (Pre.maps _ (H U x z)).cls (j.thenMap (multiply D x y z)).plain =
      (Pre.maps _ (H U x z)).cls r.plain :=
  RealizedProduct.recovers (division D x y z) _

def left (D : Binary h U a) (p : U.layer.X (bd x x)) (y : A.X a) :
    Transform (H U x y) (H U x y) :=
  RealizedProduct.left (division D x x y) ((D.out x x y).action ()) (Labels.entry U.marks (name U p))

def right (D : Binary h U a) (p : U.layer.X (bd x x)) (y : A.X a) :
    Transform (H U y x) (H U y x) :=
  RealizedProduct.right (division D y x x) ((D.out y x x).action ()) (Labels.entry U.marks (name U p))

theorem compares_left (p : U.layer.X (bd x x)) (y : A.X a) (t : (theta n).Obj) :
    Homotopic ((left D p y).val t) (lambda D p y t) :=
  RealizedProduct.agrees_left (division D x x y) _ _ _ (D.comparison x x y t)

theorem compares_right (p : U.layer.X (bd x x)) (y : A.X a) (t : (theta n).Obj) :
    Homotopic ((right D p y).val t) (rho D p y t) :=
  RealizedProduct.agrees_right (division D y x x) _ _ _ (D.comparison y x x t)

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
