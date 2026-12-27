module
public import WeakUnits.EquivalenceAtPorts
public import WeakUnits.HorizontalUnitChart

@[expose] public section

/-! # Equivalence changes of generators give equivalence labels on every diagram -/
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


open Thicken
variable {X : Pre (theta 3)} {R : Pre (siteCat 3)} {q : Presents X R}
    {K : U.Ends → Type} {Q : Choices K}
    {b : Scene K (Lower.restrict R) 0}

namespace AllWords
variable {G : U.Ends → Type}
    (l : NatMap (pureNerve (two G)) ((raised R).level 0))
    (k : SegalFibrant (Support.thetaSystem 3) X) (c : Fold.Complete Fold.Top.three X)
    (g : ∀ a, Accepts l q ((letters₂ G).letter a))
include k c

theorem picture {i} {x y z : Tile G} (t : Chart.Picture i x y z)
    (a : Accepts l q (disk x)) (b : Accepts l q (disk y)) : Accepts l q (disk z) := by
  rw [← t.value]
  exact from_binary l k c t.chart ((congrArg (Accepts l q) t.first).mpr a)
    ((congrArg (Accepts l q) t.second).mpr b)

include g

theorem tile (x : Tile G) : Accepts l q (disk x) := by
  refine Tile.induction (F := fun x => Accepts l q (disk x)) (fun a => g ⟨_,a⟩) ?_ ?_ x
  · intro x y z p a b
    exact picture l k c (Chart.horizontal_picture p).choose a b
  intro x y z p a b
  exact picture l k c (Chart.vertical_chart p).choose a b

theorem all {w} (s : (pureNerve (two G)).obj w) : Accepts l q s := by
  apply from_ports l k c
  · rintro rfl
    cases s
  intro i
  rw [← disk_read ((pureNerve (two G)).res i.val s)]
  exact tile l k c g _

def lift (g : ∀ a, Accepts l q ((letters₂ G).letter a))
    (k : SegalFibrant (Support.thetaSystem 3) X) (c : Fold.Complete Fold.Top.three X) :
    NatMap (pureNerve (two G)) ((spaceOf q).level 0) where
  app s := ⟨l.app s,all l k c g s⟩
  natural f s := Subtype.ext (l.natural f s)

end AllWords

end Comparison

end
end WeakUnits.Cells.Plane
