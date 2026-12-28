module
public import WeakUnits.RectangleSquares

@[expose] public section

/-! # Naturality on the specified endpoints and their hom presheaves -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
namespace Grid
open Rect.Multi (truncated model)
open Rect.Direct (models)
open Tamsamani.Recursive.Essential (tupleSets tuples_iff)
namespace Fibres
open Outer (CompleteSegal ob)
open Outer.Action (hom)
open Multi (Fold)
open Pasting (Simp Map)
variable {n m k : Nat}
  {X : Pre (theta n)} {U : Pre (product n)}
namespace Square
variable {Y Z : Pre (theta (m+1))} {V W : Pre (product (m+1))}
    {p : Bridge Y V} {q : Bridge Z W} (s : Square p q)
    (a b : (ob (C := theta m) Y).obj 0)
open Outer.DK (onHom sends)

theorem designate :
    (s.right.val (0,(product m).pt)).app (Tuple.designate (rho m) p.map a) =
      Tuple.designate (rho m) q.map (sends s.left a) :=
  (s.component (0,(product m).pt) _).trans (congrArg (q.map.val (0,(product m).pt)).app
    (s.left.natural ((theta (m+1)).last ((rho (m+1)).obj (0,(product m).pt))) a))

theorem pairs : Tuple.send s.right (p.pair a b) =
    q.pair (sends s.left a) (sends s.left b) :=
  funext (Unital.Extension.Pin.pair_cases (s.designate a) (s.designate b))

def along {l : Rect.Direct.Pair (C := product m) V} {r : Rect.Direct.Pair (C := product m) W}
    (f : Transform V W) (h : Tuple.send f l = r) :
    Transform (Rect.Direct.hom V l) (Rect.Direct.hom W r) :=
  h ▸ Tuple.induced f l

theorem along_val {l : Rect.Direct.Pair (C := product m) V} {r : Rect.Direct.Pair (C := product m) W}
    (f : Transform V W) (h : Tuple.send f l = r)
    (t : (product m).Obj) (x : ((Rect.Direct.hom V l).obj t).obj k) :
    (((along f h).val t).app x).val = (f.val (1,t)).app x.val := by
  subst r
  rfl

def step : Square (p.step a b) (q.step (sends s.left a) (sends s.left b)) where
  left := onHom s.left a b
  right := along s.right (s.pairs a b)
  comm := by
    apply Transform.ext
    intro t n x
    exact Subtype.ext ((along_val s.right (s.pairs a b) t (((p.step a b).map.val t).app x)).trans
      (s.component (1,t) x.val))

end Square
end Fibres
end Grid
end
end WeakUnits.Theta.Direct
