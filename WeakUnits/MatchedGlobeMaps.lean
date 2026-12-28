module
public import WeakUnits.JointRestriction

@[expose] public section

/-! # The same iterated hom map in the three presentations -/

namespace WeakUnits.Tamsamani.Fibres
open Transfer Coordinates
open Recursive.Essential (Obj)
open Theta (Pre Transform)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Direct (Pair hom models)
open Theta.Direct.Grid.Fibres (Boxes)
noncomputable section
variable {m n k : Nat} {U V : Pre (grid n)} {X Y : Space.{0} n}

open Theta (theta)
open Theta.Positive.Rect (rho)
open Theta.Direct.Grid.Fibres (Bridge Globes)
open Theta.Direct.Grid (restrictGrid extendGrid toSets)
open Theta.Positive.Rect.Multi (Fold TopHoms)
open Pasting (HEquiv)
open Recursive.Essential (DK)
variable {P Q : Pre (theta n)} {p : Bridge P U} {r : Bridge Q V}
  {a : Link U X} {b : Link V Y} {f : Hom X Y} (s : Theta.Direct.Grid.Fibres.Square p r)
  {Z : Pre (theta m)}

abbrev At (a : Link U X) (b : Link V Y) (f : Hom X Y) (u : Globes P m Z) :=
  Joint a b f (p.restrict u).boxes (r.restrict (s.descend u).bound).boxes
    (s.descend u).square.right

theorem at_globe (w : Arrow a b s.right f) (u : Globes P m Z) :
    Nonempty (At s a b f u) := by
  induction u with
  | root => exact ⟨w.joint⟩
  | step u x y ih =>
    obtain ⟨d⟩ := ih
    exact d.next ((s.descend u).square.pairs x y)

theorem detect_at (u : Globes P m Z) (d : At s a b f u)
    (l : TopHoms U) (t : TopHoms V) :
    DK d.map ↔ ∀ i, HEquiv ((s.descend u).square.left.val ((rho m).obj i)) := by
  have x := (on_grid (p.restrict u).boxes p.folded l).2
  have y := (on_grid (r.restrict (s.descend u).bound).boxes r.folded t).2
  exact (d.arrow.detects (p.restrict u).map.folded
    (r.restrict (s.descend u).bound).map.folded x y).trans
      (forall_congr' (s.compare_at u))

theorem at_theta {P Q : (Theta.Direct.spaces n).Obj}
    (g : (Theta.Direct.spaces n).Hom P Q) (u : Globes P.val m Z) :
    Nonempty (At (Theta.Direct.Grid.Fibres.thetaSquare (X := P) (Y := Q) g)
      (atModel ((restrictGrid n).obj P)) (atModel ((restrictGrid n).obj Q))
      ((toSets n).map g) u) :=
  at_globe _ (modelSquare ((restrictGrid n).map g)) u

theorem at_complete {U V : (models n).Obj}
    (g : (models n).Hom U V) (u : Globes ((extendGrid n).obj U).val m Z) :
    Nonempty (At (Theta.Direct.Grid.Fibres.gridSquare (U := U) (V := V) g)
      (atModel U) (atModel V) ((Theta.Direct.Grid.components n).map g) u) :=
  at_globe _ (modelSquare (U := U) (V := V) g) u

end
end WeakUnits.Tamsamani.Fibres
