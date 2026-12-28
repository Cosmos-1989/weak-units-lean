module
public import WeakUnits.MatchedDetection

@[expose] public section

/-! # Comparing iterated restrictions of a given map on both sides -/

namespace WeakUnits.Tamsamani.Fibres
open Transfer Coordinates
open Recursive.Essential (Obj)
open Theta (Pre Transform)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Direct (Pair hom models)
open Theta.Direct.Grid.Fibres (Boxes)
noncomputable section
variable {m n k : Nat} {U V : Pre (grid n)} {X Y : Space.{0} n}

open Theta.Direct.Grid.Fibres.Square (along along_val)
open Theta.Positive.Rect.Tuple (send)
variable {S T : Pre (grid (n+1))} {A B : Space.{0} (n+1)}
  {l : Link S A} {r : Link T B} {q : Transform S T} {g : Hom A B}

structure Joint (p : Link U X) (r : Link V Y) (f : Hom X Y)
    {m : Nat} {W Z : Pre (grid m)} (b : Boxes U m W) (c : Boxes V m Z)
    (q : Transform W Z) where
  src : Space.{0} m
  tgt : Space.{0} m
  dom : Homs X m src
  cod : Homs Y m tgt
  map : Hom src tgt
  original : OverMap f dom cod map
  left : Link W src
  right : Link Z tgt
  first : Matches p b dom left
  last : Matches r c cod right
  arrow : Arrow left right q map

variable {p : Link U X} {r : Link V Y} {f : Hom X Y}
  {S T : Pre (grid (m+1))} {b : Boxes U (m+1) S} {c : Boxes V (m+1) T}
  {q : Transform S T}

def Arrow.joint {v : Transform U V} (s : Arrow p r v f) :
    Joint p r f .root .root v :=
  ⟨X,Y,.root,.root,f,.root,p,r,.root,.root,s⟩

theorem Joint.next (d : Joint p r f b c q)
    {z : Pair (C := grid m) S} {w : Pair (C := grid m) T}
    (e : send q z = w) :
    Nonempty (Joint p r f (.step b z) (.step c w) (along q e)) := by
  obtain ⟨a,rfl⟩ := d.left.grid_onto (m := 1) z
  have k := e.symm.trans (d.arrow.grid_pair a)
  revert e
  subst w
  intro e
  exact ⟨_,_,_,_,_,d.original.step (d.arrow.sets a),_,_,d.first.step a,
    d.last.step (d.arrow.next a),d.arrow.cut a⟩

open Theta.Positive.Rect.Multi (Fold TopHoms)

theorem on_grid {W : Pre (grid m)} (u : Boxes U m W)
    (a : Fold n U) (b : TopHoms U) : Fold m W ∧ TopHoms W := by
  induction u with
  | root => exact ⟨a,b⟩
  | step _ z ih => exact ⟨ih.1.onTuple z,ih.2.onTuple ih.1 z⟩

end
end WeakUnits.Tamsamani.Fibres
