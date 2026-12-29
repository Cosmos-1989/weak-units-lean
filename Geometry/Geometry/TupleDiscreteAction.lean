module
public import Geometry.TupleDiagramAction

@[expose] public section

/-! # The strict action on the name of each tuple in the discretization -/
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

theorem pack_res (t : Tamsamani.Shape n) (x : (D (Tamsamani.fibre l.row a)).pt t k) :
    (D l.row).res (join d (Op.ident t)) (Tamsamani.Delta.ident k)
      (packDAt a t x) =
    packDAt (a ∘ d.app) t ((mapD (fibreMap l.row a d)).app (p := t) (k := k) x) := by
  have h := packD_res (X := l.row) (a := a) d (Op.ident t) x
  have i : pcRes (H (Tamsamani.fibre l.row a)) (Op.ident t) x = x :=
    (D (Tamsamani.fibre l.row a)).ident (p := t) (k := k) x
  rw [i] at h
  exact h

def action :
    Tamsamani.Fibres.Arrow (l.cut a) (l.cut (a ∘ d.app))
      (Sites.readMap (Index.onFibre (restrictIndex d a)))
      (fibreMap A (l.list a) d) where
  row := fibreMap l.row a d
  gridMap := square_chart d a
  setMap := by
    intro t k x
    apply Subtype.ext
    exact (l.name.nat (join d (Op.ident t)) (Tamsamani.Delta.ident k) (packDAt a t x)).symm.trans
      (congrArg (l.name.app (p := cons r t) (k := k)) (pack_res d a t x))

theorem natural :
    Index.onFibre (restrictIndex d a) ≫ Index.component _ =
      Index.component _ ≫ Index.onDerived (restrictIndex d a) :=
  Index.natural _

end
end WeakUnits.Geometry.Sites.InnerTuples.Discretization
