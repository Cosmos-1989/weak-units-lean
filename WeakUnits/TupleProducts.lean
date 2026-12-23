module
public import WeakUnits.FoldedProducts

@[expose] public section

/-! # The strict tuple fibre commutes with arbitrary small products -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}


namespace Rect
noncomputable section
open Boundary (Good under suspended closed)
open Pasting (StringDiagram KanObject HEquiv SimpIso)
open Outer (CompleteSegal)

namespace Tuple
open Prolong.Full.InnerIndex (lane laneMap move move_id move_comp move_natural)
open Pasting (discrete)
open Cartesian (prod)
variable {Y Z : Pre (delta C)} {A B L : Pre C} {a b d : Nat}


open Prolong (lattice)
open Prolong.Full (rows)
open Prolong.Fixed (vertices_kan)
open Pasting.Families (pi)

variable {z : Points Y a} {u : Points Z a}

open Prolong (graph read Segal v_e)
open Unital.Extension.Pin (unitStep)
open Pasting (PartialMap KanFibration val_eq)
open Assembly (fullProd gather project)

variable {I : Type} {E : I → Pre (delta C)}

def split (z : Points (fullProd E) a) : Transform (fibre (fullProd E) z)
    (fullProd (fun i => fibre (E i) (send (project E i) z))) :=
  gather fun i => induced (project E i) z

def splitIso (z : Points (fullProd E) a) (x : C.Obj) :
    SimpIso ((fibre (fullProd E) z).obj x)
      ((fullProd (fun i => fibre (E i) (send (project E i) z))).obj x) where
  to := (split z).val x
  inv := ⟨fun t => ⟨fun i => (t i).val,fixed_iff.mpr fun j =>
    funext fun i => fixed_iff.mp (t i).property j⟩,fun _ _ => Subtype.ext rfl⟩
  left _ := Subtype.ext rfl
  right _ := funext fun _ => Subtype.ext rfl
end Tuple
end
end Rect

end Positive
end WeakUnits.Theta
