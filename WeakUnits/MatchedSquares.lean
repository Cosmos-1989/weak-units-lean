module
public import WeakUnits.DiscreteTopClasses

@[expose] public section

/-! # Restriction of a comparison square to a prescribed hom -/

namespace WeakUnits.Tamsamani.Fibres
open Transfer Coordinates
open Recursive.Essential (Obj)
open Theta (Pre Transform)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Direct (Pair hom models)
open Theta.Direct.Grid.Fibres (Boxes)
noncomputable section
variable {m n k : Nat} {U V : Pre (grid n)} {X Y : Space.{0} n}

open Theta.Direct.Grid.Fibres.Square (along along_val)
open Theta.Positive.Rect.Tuple (send)
variable {S T : Pre (grid (n+1))} {A B : Space.{0} (n+1)}
  {l : Link S A} {r : Link T B} {q : Transform S T} {g : Hom A B}

structure Arrow (p : Link U X) (s : Link V Y) (v : Transform U V) (f : Hom X Y) where
  row : Hom p.row s.row
  gridMap : Square p.chart s.chart row v
  setMap : ∀ {t k} (x : (D p.row).pt t k), f.app (p.name.app x) = s.name.app ((mapD row).app x)

def square (f : Transform U V) :
    Arrow (link U) (link V) f (mapD (readMap f)) :=
  ⟨readMap f,fun _ => rfl,fun _ => rfl⟩

def modelSquare {U V : (models n).Obj} (f : (models n).Hom U V) :
    Arrow (atModel U) (atModel V) f ((Theta.Direct.Grid.components n).map f) :=
  square f

def through {z : Tuple A 1} {t : Tuple B 1} (g : Hom A B)
    (e : (fun i => g.app (z i)) = t) : Hom (fibre A z) (fibre B t) :=
  e ▸ fibreNat g z

theorem through_val {z : Tuple A 1} {t : Tuple B 1} (g : Hom A B)
    (e : (fun i => g.app (z i)) = t) {d : Shape n} (x : (fibre A z).pt d k) :
    ((through g e).app x).val = g.app x.val := by
  subst t
  rfl

namespace Arrow
variable (s : Arrow l r q g) (a : Tuple l.row 1)

abbrev next : Tuple r.row 1 := fun i => s.row.app (a i)

theorem grid_pair :
    send q (l.chart.list a) = r.chart.list (s.next a) :=
  funext fun i => (Square.atObj s.gridMap (a i)).symm

theorem sets : (fun i => g.app (l.list a i)) = r.list (s.next a) :=
  funext fun i => s.setMap (dobj l.row (a i))

def cut : Arrow (l.cut a) (r.cut (s.next a)) (along q (s.grid_pair a)) (through g (s.sets a)) where
  row := fibreNat s.row a
  gridMap := fun {t _} x => Subtype.ext ((s.gridMap x.val).trans
    (along_val q (s.grid_pair a) (idx t) ((l.cut a).chart.map.app x)).symm)
  setMap := by
    intro t k x
    refine Subtype.ext ((through_val g (s.sets a) _).trans ?_)
    exact (s.setMap (t := cons 1 t) (k := k) (packDAt a t x)).trans
      (congrArg (r.name.app (p := cons 1 t) (k := k)) (packD_natural s.row x))

end Arrow

end
end WeakUnits.Tamsamani.Fibres
