module
public import WeakUnits.NamedGridObjects

@[expose] public section

/-! # Comparison on the hom of the two chosen labels -/

namespace WeakUnits.Tamsamani.Named
open Transfer Coordinates
open Recursive (inverse forth)
open Recursive.Essential (Obj Eqv eqv_map)
open Theta (Pre Transform theta)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Tuple (designate object_equiv)
open Theta.Direct.Grid.Fibres (Bridge Globes)
open Tamsamani.Fibres (Link Arrow)
open Theta.Positive.Outer (ob)
open Theta.Positive.Rect (rho)
open Cells (StrictMap)
noncomputable section
variable {n : Nat} {U V : Pre (grid (n+1))} {P Q : Pre (theta (n+1))}
  {X Y : Space.{0} (n+1)}

open Theta.Positive.Rect.Direct (Pair)
open Theta.Positive.Rect.Tuple (send)
open Theta.Direct.Grid.Fibres.Square (along)
open Tamsamani.Fibres (through)
open Theta.Positive.Unital.Extension.Pin (pair_cases)
open Recursive.Essential (pair)
open Theta.Positive.Outer.Action (hom)

def reindex (l : Link U X) (a : Tuple l.row 1) {z : Pair (C := grid n) U}
    {t : Tuple X 1} (h : l.chart.list a = z) (w : l.list a = t) :
    Link (Theta.Positive.Rect.Direct.hom U z) (fibre X t) :=
  h ▸ w ▸ l.cut a

def reindexArrow {l : Link U X} {r : Link V Y} {v : Transform U V} {f : Hom X Y}
    (s : Arrow l r v f) (a : Tuple l.row 1) (b : Tuple r.row 1)
    {z : Pair (C := grid n) U} {w : Pair (C := grid n) V} {t : Tuple X 1} {u : Tuple Y 1}
    (h : l.chart.list a = z) (i : r.chart.list b = w) (j : l.list a = t) (k : r.list b = u)
    (e : s.next a = b) (g : send v z = w) (d : (fun m => f.app (t m)) = u) :
    Arrow (reindex l a h j) (reindex r b i k) (along v g) (through f d) := by
  subst z w t u b
  exact s.cut a

variable (p : Stage P X) (x y : Vertex P)

def both : Tuple p.link.row 1 := pair p.link.row (lift p x) (lift p y)

theorem chart_pair :
    p.link.chart.list (both p x y) = p.rect.pair x y :=
  funext (pair_cases (lift_value p x) (lift_value p y))

theorem set_pair :
    p.link.list (both p x y) = pair X (read p x) (read p y) :=
  funext (pair_cases rfl rfl)

def down :
    Stage (hom (C := theta n) P x y) (fibre X (pair X (read p x) (read p y))) where
  boxes := _
  rect := p.rect.step x y
  link := reindex p.link (both p x y) (chart_pair p x y) (set_pair p x y)

def stage {n : Nat} (P : (Theta.Direct.spaces n).Obj) :
    Stage P.val ((Theta.Direct.Grid.toSets n).obj P).val :=
  ⟨_,Theta.Direct.Grid.Fibres.fromTheta P,Fibres.atModel _⟩

end
end WeakUnits.Tamsamani.Named
