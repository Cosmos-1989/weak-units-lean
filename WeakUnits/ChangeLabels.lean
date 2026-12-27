module
public import WeakUnits.ChangeDiagram
public import WeakUnits.ChangeAlphabet

@[expose] public section

/-! # Labelling the freely composable changes and reading each three-cell -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison


open Fold.Top
variable {X : Pre (theta 3)} {R : Pre (siteCat 3)} {q : Presents X R}
    {D : Fold.Top.Diagram q} {K : U.Ends → Type} {Q : Choices K}
    {b : Scene K (Lower.restrict R) 0}

structure Labels (D : Fold.Top.Diagram q) (Q : Choices K) (b : Scene K (Lower.restrict R) 0) where
  lab : NatMap (pureNerve (two (Change Q))) (D.space.level 0)
  left : ∀ {u} (s : (pureNerve (two (Change Q))).obj u),
    (D.start.val u).app (lab.app s) = (Change.on (Change.sourceMap Q) b).val s trivial
  right : ∀ {u} (s : (pureNerve (two (Change Q))).obj u),
    (D.finish.val u).app (lab.app s) = (Change.on (Change.targetMap Q) b).val s trivial
  cell : ∀ w x y, Q w x y → (Cells q).obj 0
  reads : ∀ w x y (a : Q w x y),
    lab.app ((letters₂ (Change Q)).letter ⟨_,⟨x,y,a⟩⟩) = D.globe.app (cell w x y a)

namespace Labels
variable (F : Labels D Q b) (H : D.Deformation)

def run : Scene (Change Q) (Lower.restrict R) 1 where
  val s _ := (H.hom _).run ((D.space.obj _).constant (F.lab.app s) 1) (Pasting.Arrow.ident _)
  natural := by
    intro u v f s _
    have t : (D.space.obj u).constant (F.lab.app ((pureNerve _).res f s)) 1 =
        (D.space.act f).app ((D.space.obj v).constant (F.lab.app s) 1) :=
      (congrArg (fun a => (D.space.obj u).constant a 1) (F.lab.natural f s)).trans
        ((D.space.act f).natural _ _).symm
    exact (congrArg (fun a => (H.hom u).run a (Pasting.Arrow.ident 1)) t).trans
      (H.natural f _ _)

theorem read (w x y) (a : Q w x y) :
    Change.read Q (F.run H) w x y a = (D.motion H).edge (F.cell w x y a) := by
  exact congrArg (fun t => (H.hom (peak 2)).run t (Pasting.Arrow.ident 1))
    ((congrArg (fun t => (D.space.obj (peak 2)).constant t 1) (F.reads w x y a)).trans
      (D.globe.natural _ _).symm)

end Labels

end Comparison

end
end WeakUnits.Cells.Plane
