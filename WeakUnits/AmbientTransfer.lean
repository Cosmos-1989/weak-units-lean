module
public import WeakUnits.HigherMorphism
public import WeakUnits.ComputadSubstitutions
public import WeakUnits.SelectedFrame

@[expose] public section

/-! # A map of ambient nerves over a substitution on generators -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval NerveStep
variable {P P' P'' : Rules} {Z : Three P} {Z' : Three P'} {Z'' : Three P''}
    {C : Computad Z} {D : Computad Z'} {E : Computad Z''}
noncomputable section

open Enriched Boundary Theta.Strings Theta.Collapse.Wreath

open Cells
namespace Ambient
variable {U : Ambient C} {V : Ambient D} {W : Ambient E} {x : (theta 4).Obj}

structure Transfer (U : Ambient C) (V : Ambient D) where
  gen : Map₃ C D
  map : NatMap U.nerve V.nerve
  lower : ∀ {x} (t : C.three.obj x), map.app (U.include₃.app t) = V.include₃.app (gen.three.app t)

def pointStep (U : Ambient C) :
    Cells.Step (FaceMap.ident initial) (objects C.graph.Obj) U.bottom.vertices :=
  ⟨U.points.val,fun h => False.elim h⟩

namespace Transfer
variable (h : Transfer U V) (k : Transfer V W)

theorem grid_map (t : C.two.obj x) :
    h.map.app (U.include₂.app t) = V.include₂.app (h.gen.two.app t) :=
  (h.lower _).trans (congrArg V.include₃.app (h.gen.third.lower_map t))

theorem path_map (t : C.one.obj x) :
    h.map.app (U.include₁.app t) = V.include₁.app (h.gen.one.app t) :=
  (h.grid_map _).trans (congrArg V.include₂.app (h.gen.second.lower_map t))

theorem point_map (t : C.graph.Obj) :
    h.map.app (U.include₀.app (x := disk₀) t) = V.include₀.app (x := disk₀) (h.gen.obj t) :=
  (h.path_map _).trans (congrArg V.include₁.app (h.gen.first.lower_map _))

def base : Family.Morphism (FaceMap.ident initial) U.bottom V.bottom :=
  Family.Morphism.start h.map

def lines : Family.Morphism (onObjects h.gen.obj).next U.lines V.lines :=
  h.base.higher U.pointStep V.pointStep (onObjects h.gen.obj) (fun _ t => h.point_map t)

def word (a : Pair C) (p : Positive a) :
    Positive (C := D) ((onObjects h.gen.obj).next.map a) where
  path := h.gen.word p.path
  src := (h.gen.toMap₁.src _).trans (congrArg _ p.src)
  dst := (h.gen.toMap₁.dst _).trans (congrArg _ p.dst)
  ne := h.gen.nonempty _ p.ne

theorem word_eq (a : Pair C) (p : Positive a) :
    (h.lines.app a).app (U.path p) = V.path (h.word a p) :=
  Subtype.ext (h.path_map (x := disk₁) p.path)

def one : Cells.Step (onObjects h.gen.obj).next U.paths.layer V.paths.layer :=
  Choice.restrict _ _ h.lines.vertex h.word fun a p => (h.word_eq a p).symm

def planes : Family.Morphism h.one.next U.planes V.planes :=
  h.lines.higher U.paths.embed V.paths.embed h.one h.word_eq
end Transfer
end Ambient
end
end WeakUnits.Rewriting.Computad
