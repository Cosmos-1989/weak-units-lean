module
public import Geometry.TupleChartSquare

@[expose] public section

/-! # Outer simplicial operators on fixed fibres and coordinate charts -/
namespace WeakUnits.Geometry.Sites.InnerTuples.Discretization
open CategoryTheory
open Theta (Pre Transform)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Tuple (send)
open Tamsamani Tamsamani.Transfer Tamsamani.Coordinates
open Tamsamani.Fibres (Link)
noncomputable section
variable {m n r k : ℕ} {U V : Full (grid (n+1))}
    {A B : Tamsamani.Space.{0} (n+1)}
    {l : Link (read U) A}
    (d : Tamsamani.Delta r m) (a : Tamsamani.Tuple l.row m)

def restrictIndex : Index.atTuple U (l.chart.list a) ⟶
    Index.atTuple U (l.chart.list (a ∘ d.app)) :=
  Index.Map.mk (𝟙 U) (ordinal d) (fun _ => rfl)

theorem value (t : (grid n).Obj)
    (x : ((Theta.Positive.Rect.Tuple.fibre (read U) (l.chart.list a)).obj t).obj k) :
    (((Sites.readMap (Index.onFibre (restrictIndex d a))).val t).app x).val =
      ((read U).act (x := (r,t)) (y := (m,t)) (ordinal d,(grid n).unit t)).app x.val := by
  have e := Index.onFibre_forget (restrictIndex d a)
  exact congrArg (fun j : InnerTuples.fibre U (l.chart.list a) ⟶ row U r =>
    ((Sites.readMap j).val t).app x) e

theorem restrict_grid (p : Tamsamani.Shape n)
    (x : l.row.pt (cons m p) k) :
    l.chart.map.app (l.row.res (join d (Op.ident p)) (Tamsamani.Delta.ident k) x) =
    ((read U).act (x := (r,idx p)) (y := (m,idx p))
      (ordinal d,(grid n).unit _)).app (l.chart.map.app x) := by
  rw [l.chart.map.nat]
  change ((read U).obj (r,idx p)).act (Pasting.Arrow.ident k)
    (((read U).act (x := (r,idx p)) (y := (m,idx p))
      (ordinal d,Tamsamani.Coordinates.op (Op.ident p))).app (l.chart.map.app x)) = _
  rw [op_ident,Pasting.Simp.ident]

theorem square_chart :
    Square (l.cut a).chart (l.cut (a ∘ d.app)).chart (fibreMap l.row a d)
      (Sites.readMap (Index.onFibre (restrictIndex d a))) :=
  fun {t _} x => Subtype.ext ((restrict_grid d t x.val).trans
    (value d a (idx t) ((l.cut a).chart.map.app x)).symm)

end
end WeakUnits.Geometry.Sites.InnerTuples.Discretization
