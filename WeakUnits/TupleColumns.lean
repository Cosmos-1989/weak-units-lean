module
public import WeakUnits.TupleSpines

@[expose] public section

/-! # A string with prescribed vertices is a product of independent homs -/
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

abbrev prescribed (Y : Pre (delta C)) (z : Points Y a) (x : C.Obj) :=
  (Pasting.Arc.fibre (projectNodes Y a x) (place Y x z)).toSimp

abbrev links (Y : Pre (delta C)) (z : Points Y a) :=
  fullProd (fun i => fibre Y (edge z i))

def separate (Y : Pre (delta C)) (z : Points Y a) (x : C.Obj) :
    SimpIso (prescribed Y z x) ((links Y z).obj x) where
  to := ⟨fun t i => ⟨t.val.column i,
      fixed_iff.mpr (two (P := fun j =>
          ((atVertex Y j).val x).app (t.val.column i) =
            (Y.obj (0,x)).constant (entry Y x (edge z i j)) _)
        ((t.val.left i).trans (congrFun t.property _))
        ((t.val.right i).trans (congrFun t.property _)))⟩,
    fun _ _ => funext fun _ => Subtype.ext rfl⟩
  inv := ⟨fun t => ⟨⟨fun i => (Y.obj (0,x)).constant (entry Y x (z i)) _,
      fun i => (t i).val,fun i => fixed_iff.mp (t i).property 0,
        fun i => fixed_iff.mp (t i).property 1⟩,rfl⟩,
    fun u _ => Subtype.ext (StringDiagram.Entry.ext
      (fun _ => ((Y.obj (0,x)).constant_natural _ u).symm) (fun _ => rfl))⟩
  left t := Subtype.ext (StringDiagram.Entry.ext (fun _ => congrFun t.property.symm _)
    (fun _ => rfl))
  right _ := funext fun _ => Subtype.ext rfl

def segal (Y : Pre (delta C)) (z : Points Y a) : Transform (fibre Y z) (links Y z) where
  val x := (Pasting.Over.map (f := read (rows Y) a x) (g := Pasting.identity _)
    (coords Y a x) (projectNodes Y a x) (fun _ => rfl)
    (x := place Y x z) rfl).thenMap (separate Y z x).to
  natural f t := funext fun i => Subtype.ext ((move Y (unitStep i).val).natural f t.val)

theorem segal_equiv (k : InjectiveFibrant Y) (h : Segal (rows Y))
    (z : Points Y a) (x : C.Obj) : HEquiv ((segal Y z).val x) := by
  have u : KanObject (pi (fun _ : Fin (a+1) => Y.obj (0,x))) := Pasting.Families.kan (fun _ : Fin (a+1) => object_kan k (0,x))
  exact (Pasting.Over.equiv (f := read (rows Y) a x) (g := Pasting.identity _)
    (coords Y a x) (projectNodes Y a x) (fun _ => rfl) (x := place Y x z) rfl
    (coordinates_kan k a x) (project_kan k _ _) u u (h _ _) ⟨Pasting.identity _,.refl _,.refl _⟩).comp
      (.of_iso (separate Y z x))
end Tuple
end
end Rect

end Positive
end WeakUnits.Theta
