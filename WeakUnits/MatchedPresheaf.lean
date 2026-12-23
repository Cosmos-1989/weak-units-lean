module
public import WeakUnits.PureBinaryPorts
public import WeakUnits.TransportPairs

@[expose] public section

/-! # A strict pair and its entire lower boundary with a path between the labels -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Matching
open Pasting.Arc (atEnd Joins Covers Separates)
variable {a b c : (siteCat n).Obj}

/-- The source of the lower maps can be extended by the empty set on
the higher shapes. Only its values along the lower skeleton are used. -/
structure Data (n : Nat) where
  Y : Pre (siteCat n)
  R : SetPre (siteCat n)
  A : Fin 2 → SetPre (siteCat n)
  leg : ∀ j, NatMap R (A j)
  mark : ∀ j, NatMap (A j) (Y.level 0)
  path : NatMap R (Y.level 1)
  ends : ∀ {a} (r : R.obj a) j, atEnd (X := Y.obj a) (path.app r) j = (mark j).app ((leg j).app r)


variable {D E F : Data n}

abbrev Rim (D : Data n) (c : (siteCat n).Obj) := Label ((bound n).sk c) D.R
abbrev Cells (D : Data n) (c : (siteCat n).Obj) := ∀ j, (D.A j).obj c
def Faces (r : Rim D c) (t : Cells D c) :=
  ∀ j, ((bound n).unitAt (D.A j)).app (t j) = r.post (D.leg j)

abbrev marked (D : Data n) (t : Cells D c) (j : Fin 2) : (D.Y.obj c).obj 0 := (D.mark j).app (t j)

abbrev boundary (D : Data n) (c : (siteCat n).Obj) :=
  ((bound n).unit D.Y).val c

/-- Paths are witnesses of membership. They do not form part of the
data in the highest dimension. The specified lower diagram is retained. -/
structure Pair (D : Data n) (c : (siteCat n).Obj) where
  rim : Rim D c
  cells : Cells D c
  faces : Faces rim cells
  link : Joins (boundary D c) (rim.post D.path) (marked D cells 0) (marked D cells 1)

namespace Pair

theorem ext {s t : Pair D c} (r : s.rim = t.rim) (e : ∀ j, s.cells j = t.cells j) : s = t := by
  cases s
  cases t
  cases r
  cases funext e
  rfl

def res (f : (siteCat n).hom b c) (t : Pair D c) : Pair D b where
  rim := (bound n).move f t.rim
  cells j := (D.A j).res f (t.cells j)
  faces := by
    intro j
    exact (((bound n).unitAt (D.A j)).natural f (t.cells j)).trans
      (congrArg ((bound n).move f) (t.faces j))
  link := by
    have h := t.link.map (q := boundary D b) (D.Y.act f) (((bound n).right D.Y).act f)
      (Pasting.Map.ext fun z => ((bound n).unit D.Y).natural f z)
    unfold marked
    rw [(D.mark 0).natural,(D.mark 1).natural]
    exact h

end Pair

def middle (D : Data n) : SetPre (siteCat n) where
  obj := Pair D
  res := Pair.res
  ident t := Pair.ext ((bound n).move_unit t.rim) fun j => (D.A j).ident _
  comp f g t := Pair.ext ((bound n).move_mul f g t.rim) fun j => (D.A j).comp f g _

def projection (D : Data n) (j : Fin 2) : NatMap (middle D) (D.A j) :=
  ⟨fun t => t.cells j,fun _ _ => rfl⟩

def rims (D : Data n) : NatMap (middle D) ((bound n).cosk D.R) :=
  ⟨fun t => t.rim,fun _ _ => rfl⟩

end Matching

end
end WeakUnits.Theta.Positive.PureSite
