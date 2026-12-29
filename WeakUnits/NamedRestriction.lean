module
public import WeakUnits.DiscreteLabelling

@[expose] public section

/-! # Restricting a map to named endpoints in both presentations -/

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

open Theta.Positive.Outer.DK (onHom sends)
open Theta.Collapse.Wreath (susp)

variable {p : Stage P X} {q : Stage Q Y} {f : Transform P Q} {g : Hom X Y}

structure Restrict (s : Map p q f g) (x y : Vertex P) (a b : Vertex Q) where
  thetaMap : Transform (hom (C := theta n) P x y) (hom (C := theta n) Q a b)
  setsMap : Hom (fibre X (pair X (read p x) (read p y))) (fibre Y (pair Y (read q a) (read q b)))
  compares : Map (down p x y) (down q a b) thetaMap setsMap
  theta_val : ∀ (t : (theta n).Obj) {k} (z : ((hom (C := theta n) P x y).obj t).obj k),
    ((thetaMap.val t).app z).val = (f.val (susp t)).app z.val
  sets_val : ∀ (t : Shape n) {k} (z : (fibre X (pair X (read p x) (read p y))).pt t k),
    (setsMap.app z).val = g.app z.val

def restrict (s : Map p q f g) (x y : Vertex P) {a b : Vertex Q}
    (i : (f.val (theta (n+1)).pt).app x = a) (j : (f.val (theta (n+1)).pt).app y = b) :
    Restrict s x y a b := by
  subst a b
  exact ⟨_,_,s.step x y,fun _ {_} _ => rfl,fun _ {_} z => Fibres.through_val g (s.pair_map x y) z⟩

end
end WeakUnits.Tamsamani.Named
