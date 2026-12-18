module
public import WeakUnits.TowerMaps

@[expose] public section

/-! # Substitution along a target map using the lower labelling squares -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

namespace Tower

variable {g : Transform X Y} {k : Transform Y Z}

def onEdges (g : Transform X Y) : First X Y :=
  Map₁.ofEdges (C := source₁ X) (D := source₁ Y)
    (g.level 0 |>.app (x := disk₀)) (g.level 0 |>.app (x := disk₁)) (by
      intro i e
      erw [edge_ends,edge_ends]
      cases e <;> exact (g.level 0).natural _ _)

def Commutes₁ (A : Paths X) (A' : Paths Y) (g : Transform X Y) :=
  A.label.seq (g.level 0) = (onEdges g).one.seq A'.label

def onBox (c : Commutes₁ A A' g) (i : Box A) : Box A' where
  side e := (onEdges g).word (i.side e)
  nonempty e := (onEdges g).nonempty _ (i.nonempty e)
  src := ((onEdges g).src _).trans ((congrArg _ i.src).trans ((onEdges g).src _).symm)
  dst := ((onEdges g).dst _).trans ((congrArg _ i.dst).trans ((onEdges g).dst _).symm)
  image := (g.level 0).app i.image
  faces e := ((g.level 0).natural _ _).symm.trans ((congrArg (g.level 0).app (i.faces e)).trans
    (congrArg (fun p : NatMap (source₁ X).one (Y.level 0) => p.app (x := disk₁) (i.side e)) c))

def onBoxes (c : Commutes₁ A A' g) : Second A A' :=
  Map₂.ofBoxes (atPlane A A' (onEdges g)) (onBox c)
    (fun i t => (congrArg (onEdges g).word (A.ends i t)).trans (A'.ends (onBox c i) t).symm)

def Commutes₂ (B : Plane A) (B' : Plane A') (c : Commutes₁ A A' g) :=
  B.label.seq (g.level 0) = (onBoxes c).two.seq B'.label

variable {c : Commutes₁ A A' g}

def onCube (d : Commutes₂ B B' c) (i : Filler B) : Filler B' where
  side e := (onBoxes c).grid (i.side e)
  selected e := (onBoxes c).selected (i.selected e)
  src := ((onBoxes c).parallel (i.selected false) i.src i.dst).1
  dst := ((onBoxes c).parallel (i.selected false) i.src i.dst).2
  image := (g.level 0).app i.image
  faces e := ((g.level 0).natural _ _).symm.trans ((congrArg (g.level 0).app (i.faces e)).trans
    (congrArg (fun p : NatMap A.plane.two (Y.level 0) => p.app (x := disk₂) (i.side e)) d))

def onCubes (d : Commutes₂ B B' c) : Third B B' :=
  Map₃.ofCubes (atSpace B B' (onBoxes c)) (onCube d)
    (fun i e => (congrArg (onBoxes c).grid (B.ends i e)).trans (B'.ends (onCube d i) e).symm)
end Tower
end
end WeakUnits.Rewriting.Construction
