module
public import WeakUnits.MatchedGlobeMaps

@[expose] public section

/-! # Top cells of the Θ object over the corresponding discrete boundary -/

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

variable {S T : Pre (grid 0)} {A B : Space.{0} 0} {K L : Pre (theta 0)}
    (j : Bridge K S) (l : Link S A)

def label (x : (K.obj ()).obj 0) : Obj A :=
  l.cell ((j.map.val ()).app x)

theorem label_onto : Function.Surjective (label j l) := by
  intro y
  obtain ⟨y,rfl⟩ := l.hits y
  obtain ⟨x,h⟩ := (j.equiv ()).onto y
  exact ⟨x,(l.same _ _).mpr h⟩

theorem label_iff (x y : (K.obj ()).obj 0) :
    label j l x = label j l y ↔ (K.obj ()).cls x = (K.obj ()).cls y :=
  (l.same _ _).trans ⟨(j.equiv ()).one,congrArg (j.map.val ()).components⟩

theorem label_arrow {j : Bridge K S} {l : Link S A} {k : Bridge L T} {r : Link T B}
    {g : Hom A B} (w : Theta.Direct.Grid.Fibres.Square j k) (d : Arrow l r w.right g)
    (x : (K.obj ()).obj 0) :
    g.app (label j l x) = label k r ((w.left.val ()).app x) :=
  (d.cells _).trans (congrArg r.cell (w.component () x))

theorem at_top {P Q : (Theta.Direct.spaces n).Obj}
    (g : (Theta.Direct.spaces n).Hom P Q) (u : Globes P.val 0 K) :
    let s := Theta.Direct.Grid.Fibres.thetaSquare (X := P) (Y := Q) g
    ∃ d : At s (atModel ((restrictGrid n).obj P)) (atModel ((restrictGrid n).obj Q))
        ((toSets n).map g) u,
      let w := (s.descend u).square
      (∀ x, d.map.app (label ((Theta.Direct.Grid.Fibres.fromTheta P).restrict u).map d.left x) = label ((Theta.Direct.Grid.Fibres.fromTheta Q).restrict
        (s.descend u).bound).map d.right ((w.left.val ()).app x)) ∧
      ((Theta.Direct.spaces n).weak g → Iso d.map) := by
  obtain ⟨d⟩ := at_theta (P := P) (Q := Q) g u
  exact ⟨d,label_arrow _ d.arrow,fun h => d.original.preserves ((toSets n).weak g h)⟩

end
end WeakUnits.Tamsamani.Fibres
