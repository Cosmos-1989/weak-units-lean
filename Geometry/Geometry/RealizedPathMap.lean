module
public import Geometry.VertexTrack
public import WeakUnits.PathPrefixes

@[expose] public section

/-! # A continuous map to the compact-open space of paths with prescribed endpoints -/
namespace WeakUnits.Geometry.PathRealization
open CategoryTheory Opposite SSet Convexity
open scoped Simplicial unitInterval
open Pasting
open Pasting.Arc (atEnd fibre)
open Pasting.Fillers (head finish basepoint between finish_kan)
noncomputable section
variable {X : Pasting.Simp} {x y : X.obj 0}

def shorten (x : X.obj 0) :
    Pasting.Homotopy ((MappingPath.first (basepoint x)).thenMap
      (MappingPath.sectionMap (basepoint x))) (Pasting.identity (head x)) where
  run s a := MappingPath.shorten s a
  natural u s a := (MappingPath.shorten_natural s a u).symm
  start s := MappingPath.shorten_start s
  finish s := MappingPath.shorten_end s

abbrev includePaths (x y : X.obj 0) : Pasting.Map (between x y) (head x) :=
  (fibre (finish x) y).incl

def motion (x y : X.obj 0) :=
  (((shorten x).pre (includePaths x y)).post (finish x))

def evaluate (x y : X.obj 0) :
    C(space (between x y), Path (vertex X x) (vertex X y)) where
  toFun z :=
    { toContinuousMap := Tracks.tracks (motion x y) z
      source' := ((Tracks.homotopy (motion x y)).apply_zero z).trans
        (Tracks.constant_value (((includePaths x y).thenMap
          ((MappingPath.first (basepoint x)).thenMap (MappingPath.sectionMap (basepoint x)))).thenMap
            (finish x)) x (fun _ => X.ident _) z)
      target' := ((Tracks.homotopy (motion x y)).apply_one z).trans
        (Tracks.constant_value ((includePaths x y).thenMap (finish x)) y (fun s => s.property) z) }
  continuous_toFun := continuous_induced_rng.mpr (Tracks.tracks (motion x y)).continuous

abbrev step (v : (between x y).obj 0) := Tracks.edge (shorten x) v.val

theorem start (v : (between x y).obj 0) :
    atEnd (step v) 0 = (MappingPath.sectionMap (basepoint x)).app (m := 0) () :=
  Tracks.first (shorten x) v.val

theorem stop (v : (between x y).obj 0) : atEnd (step v) 1 = v.val :=
  Tracks.last (shorten x) v.val

theorem on_vertex (v : (between x y).obj 0) (t : I) :
    evaluate x y (vertex _ v) t = Holonomy.segment ((finish x).app (step v)) t :=
  Tracks.vertex_track (motion x y) v t

end
end WeakUnits.Geometry.PathRealization
