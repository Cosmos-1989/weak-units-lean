module
public import WeakUnits.InheritedGridMaps
public import WeakUnits.TamNamedHoms

@[expose] public section

/-! # Exact hom fibres in the Tamsamani discretization -/

namespace WeakUnits.Tamsamani.Fibres
open Transfer Coordinates
open Recursive.Essential (Obj)
open Theta (Pre Transform)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Direct (Pair hom models)
open Theta.Direct.Grid.Fibres (Boxes)
noncomputable section
variable {m n k : Nat} {U V : Pre (grid n)} {X Y : Space.{0} n}

/-- In the remaining dimension the chart compares the actual grid fibre
with a multisimplicial space. Its discretization gives precisely the
indicated iterated hom of the Tamsamani object. -/
structure Link (U : Pre (grid n)) (T : Space.{0} n) where
  row : Space.{0} n
  chart : Chart row U
  name : Hom (D row) T
  iso : Iso name

def link (U : Pre (grid n)) : Link U (D (view U)) :=
  ⟨view U,standard U,.id _,Recursive.iso_id _⟩

def atModel (U : (models n).Obj) :
    Link U.val ((Theta.Direct.Grid.components n).obj U).val := link U.val

variable {S : Pre (grid (n+1))} {A : Space.{0} (n+1)} (l : Link S A)

def Link.vertex (x : Obj l.row) : Obj A := l.name.app (dobj l.row x)

theorem Link.vertices :
    Function.Injective l.vertex ∧ Function.Surjective l.vertex :=
  ⟨(l.iso _ _).1.comp (object_bijective _).1,
    (l.iso _ _).2.comp (object_bijective _).2⟩

abbrev Link.list (a : Tuple l.row m) : Tuple A m := fun i => l.vertex (a i)

def Link.cut (a : Tuple l.row m) :
    Link (Theta.Positive.Rect.Tuple.fibre S (l.chart.list a)) (fibre A (l.list a)) where
  row := fibre l.row a
  chart := l.chart.cut a
  name := (toFibre a).comp (fibreNat l.name (dtuple a))
  iso := iso_comp (iso_toFibre a) (iso_fibreNat l.iso _)

theorem Link.cut_entry (a : Tuple l.row m) {p : Shape n} (x : (D (fibre l.row a)).pt p k) :
    ((l.cut a).name.app x).val = l.name.app (k := k) (packDAt a p x) := rfl

theorem Link.grid_onto (z : Theta.Positive.Rect.Tuple.Points (C := grid n) S m) :
    ∃ a : Tuple l.row m, l.chart.list a = z := by
  obtain ⟨a,h⟩ := Classical.skolem.mp (fun i => l.chart.obj_onto (z i))
  exact ⟨a,funext h⟩

theorem Link.set_onto (t : Tuple A m) :
    ∃ a : Tuple l.row m, l.list a = t := by
  obtain ⟨a,h⟩ := Classical.skolem.mp (fun i => l.vertices.2 (t i))
  exact ⟨a,funext h⟩

end
end WeakUnits.Tamsamani.Fibres
