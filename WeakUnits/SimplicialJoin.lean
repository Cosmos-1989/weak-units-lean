module
public import WeakUnits.ThinKanNerves
public import WeakUnits.NerveTests

@[expose] public section

/-! # The simplicial join by cuts

An n-simplex consists of a monotone cut of [n] into an initial and a
final segment, and a simplex on each segment. Using maps out of the
segment nerves makes the empty face canonical, with no choice of vertex.
-/
namespace WeakUnits.Join.Nerves
open CutMaps CutMaps.Nerve
open Pasting (Arrow Simp)
open Theta.Descent (ordinalOp)
open Rezk.NerveTest (vertex edge)
variable {I J : Thin} {X Y : Simp} {m n k : Nat}

def onVertices (f : Pasting.Map (simp I) (simp J)) (x : I.Obj) :=
  (f.app (vertex (J := I) x)).app (0 : Fin 1)

theorem read_vertex (f : Pasting.Map (simp I) (simp J)) (s : Simplex I n)
    (i : Fin (n+1)) : (f.app s).app i = onVertices f (s.app i) :=
  congrArg (fun t : Simplex J 0 => t.app (0 : Fin 1)) (f.natural (Arrow.pick i) s).symm

def extract (f : Pasting.Map (simp I) (simp J)) : Map I J where
  app := onVertices f
  mono := by
    intro x y h
    let s := edge (J := I) h
    have e := (f.app s).mono (show (0 : Fin 2) ≤ 1 by decide)
    rw [read_vertex,read_vertex] at e
    exact e

theorem recover (f : Pasting.Map (simp I) (simp J)) : map (extract f) = f :=
  Pasting.Map.ext fun s => map_eq fun i => (read_vertex f s i).symm

def segment (t : Simplex interval n) (b : Bool) := sub (ordinal n) fun i => t.app i = b

def restrictSegment (u : Arrow m n) (t : Simplex interval n) (b : Bool) :
    Map (segment (thenMap (ordinalOp u) t) b) (segment t b) :=
  ⟨fun i => ⟨(ordinalOp u).app i.val,i.property⟩,fun h => (ordinalOp u).mono h⟩

structure Faces (X Y : Simp) (n : Nat) where
  cut : Simplex interval n
  left : Pasting.Map (simp (segment cut false)) X
  right : Pasting.Map (simp (segment cut true)) Y

def Faces.pull (u : Arrow m n) (z : Faces X Y n) : Faces X Y m :=
  ⟨thenMap (ordinalOp u) z.cut,(map (restrictSegment u z.cut false)).thenMap z.left,
    (map (restrictSegment u z.cut true)).thenMap z.right⟩

def join (X Y : Simp) : Simp where
  obj := Faces X Y
  act := Faces.pull
  ident _ := rfl
  comp _ _ _ := rfl

end WeakUnits.Join.Nerves
