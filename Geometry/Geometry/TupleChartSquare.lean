module
public import Geometry.TransportedTupleIndex
public import WeakUnits.MatchedSquares

@[expose] public section

/-! # Strict comparison with Tamsamani discretization over a tuple of any length -/
namespace WeakUnits.Geometry.Sites.InnerTuples.Discretization
open CategoryTheory
open Theta (Pre Transform)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Tuple (send)
open Tamsamani Tamsamani.Transfer Tamsamani.Coordinates
open Tamsamani.Fibres (Link)
noncomputable section
variable {m n r k : ℕ} {U V : Full (grid (n+1))}
    {A B : Tamsamani.Space.{0} (n+1)} {f : U ⟶ V} {g : Tamsamani.Hom A B}
    {l : Link (read U) A} {b : Link (read V) B}
    (s : Tamsamani.Fibres.Arrow l b (Sites.readMap f) g) (a : Tamsamani.Tuple l.row m)

abbrev next : Tamsamani.Tuple b.row m := fun i => s.row.app (a i)

theorem points : send (Sites.readMap f) (l.chart.list a) = b.chart.list (next s a) :=
  funext fun i => (Square.atObj s.gridMap (a i)).symm

theorem sets : (fun i => g.app (l.list a i)) = b.list (next s a) :=
  funext fun i => s.setMap (dobj l.row (a i))

def over {z : Tamsamani.Tuple A m} {t : Tamsamani.Tuple B m}
    (g : Tamsamani.Hom A B) (e : (fun i => g.app (z i)) = t) :
    Tamsamani.Hom (Tamsamani.fibre A z) (Tamsamani.fibre B t) :=
  e ▸ fibreNat g z

theorem over_val {z : Tamsamani.Tuple A m} {t : Tamsamani.Tuple B m}
    (g : Tamsamani.Hom A B) (e : (fun i => g.app (z i)) = t)
    {p : Tamsamani.Shape n} (x : (Tamsamani.fibre A z).pt p k) :
    ((over g e).app x).val = g.app x.val := by
  subst t
  rfl

def cut : Tamsamani.Fibres.Arrow (l.cut a) (b.cut (next s a))
    (Sites.readMap (Index.onFibre (Index.along f (points s a)))) (over g (sets s a)) where
  row := fibreNat s.row a
  gridMap := fun {t _} x => Subtype.ext ((s.gridMap x.val).trans
    (Index.along_val f (points s a) (idx t) _ ((l.cut a).chart.map.app x)).symm)
  setMap := by
    intro t k x
    refine Subtype.ext ((over_val g (sets s a) _).trans ?_)
    exact (s.setMap (t := cons m t) (k := k) (packDAt a t x)).trans
      (congrArg (b.name.app (p := cons m t) (k := k)) (packD_natural s.row x))

end
end WeakUnits.Geometry.Sites.InnerTuples.Discretization
