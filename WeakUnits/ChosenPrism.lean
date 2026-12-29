module
public import WeakUnits.ChosenStrings
public import WeakUnits.PrismReindexing

@[expose] public section

/-! # The prism between evaluation on lifts and marked realization on strict functors -/
namespace WeakUnits.Cells.Native.Globular.Replacement
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan
open Tamsamani Transfer
open Ordinary (Relative RelFun Change)
noncomputable section
variable {n m k l : Nat} {A B D : Model n}

namespace Chosen

variable (R : Choice n)

abbrev markedConst (k : Nat) := ((drop R k).follow (realization n)).follow
  (Parameters.enter (truncated n).contains (Pasting.simplex k))

abbrev grid (x : MG.Chain (arrows R k) m) := MG.column (units R k) x k

def comparison (x : MG.Chain (arrows R k) m) :
    Rezk.Transformation (Rezk.send (markedConst R k) (grid R x)).val
      (Rezk.send (eval R k) (grid R x)).val where
  atPos _ i := (change R k).val (x.point i)
  weak _ i := (change R k).weak (x.point i)
  natural _ h := (change R k).natural (x.arrow h)

def prism (x : MG.Chain (arrows R k) m) (t : Delta k 1) :=
  Rezk.prism (A := Rezk.send (markedConst R k) (grid R x))
    (B := Rezk.send (eval R k) (grid R x))
    (Parameters.laws (truncated n).contains (Pasting.simplex k))
    (comparison R x) (Rezk.same _) (CutMaps.thenMap (Rezk.ordinalMap t) Rezk.time)

def homotopy : Tamsamani.Hom (cylinder (strings R)) (Enriched.marked (truncated n).contains) where
  app x := prism R x.2 x.1
  nat := by
    intro p q k l a s y
    let x : MG.Chain (arrows R l) p.1 := (MG.Chain.pull (C := arrows R l) (m := q.1) y.2 a.1)
    let u := MG.column (units R l) x k
    let T : Rezk.Transformation (Rezk.send (markedConst R l) u).val (Rezk.send (eval R l) u).val :=
      ⟨fun _ i => (change R l).val (x.point i),fun _ i => (change R l).weak (x.point i),
        fun _ h => (change R l).natural (x.arrow h)⟩
    exact (Rezk.send_prism
      (A := Rezk.send (markedConst R l) u) (B := Rezk.send (eval R l) u)
      (Enriched.operator (truncated n).contains s)
      (Parameters.laws (truncated n).contains (Pasting.simplex l))
      (Parameters.laws (truncated n).contains (Pasting.simplex k))
      T (CutMaps.thenMap (Rezk.ordinalMap (s.comp y.1)) Rezk.time)).symm

theorem commutes :
    Homotopic ((projection R).comp (ordinaryAction (n := n))) (display R) :=
  .of_edge (homotopy R) rfl rfl

end Chosen
end
end WeakUnits.Cells.Native.Globular.Replacement
