module
public import WeakUnits.ComputadSubstitutions
public import WeakUnits.GeneratingTower

@[expose] public section

/-! # Substitutions at each partial stage of a labelled tower -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

namespace Tower

abbrev First (X Y : Pre (theta 4)) := Map₁ (source₁ X) (source₁ Y)
abbrev Second (A : Paths X) (A' : Paths Y) := Map₂ A.plane A'.plane
abbrev Third (B : Plane A) (B' : Plane A') := Map₃ B.space B'.space

def drop₁ (m : Second A A') : First X Y := ⟨m.obj,m.edge,m.path,m.subst⟩
def drop₂ (m : Third B B') : Second A A' :=
  ⟨⟨m.obj,m.edge,m.path,m.subst⟩,m.box,m.panel,m.boxes⟩

def atPlane (A : Paths X) (A' : Paths Y) (m : First X Y) : Map₁ A.plane A'.plane :=
  ⟨m.obj,m.edge,m.path,m.subst⟩

def atSpace (B : Plane A) (B' : Plane A') (m : Second A A') : Map₂ B.space B'.space :=
  ⟨⟨m.obj,m.edge,m.path,m.subst⟩,m.box,m.panel,m.boxes⟩

theorem second_ext {m k : Second A A'} (e : drop₁ m = drop₁ k) (b : m.box = k.box) : m = k :=
  Map₂.ext (congrArg (atPlane A A') e) b

theorem third_ext {m k : Third B B'} (e : drop₂ m = drop₂ k) (b : m.cube = k.cube) : m = k :=
  Map₃.ext (congrArg (atSpace B B') e) b

theorem box_ext {i j : Box A} (a : ∀ e, i.side e = j.side e) (b : i.image = j.image) :
    i = j := by
  rcases i with ⟨⟨s,_,_,_⟩,v,_⟩
  rcases j with ⟨⟨t,_,_,_⟩,w,_⟩
  have e : s = t := funext a
  change v = w at b
  cases e
  cases b
  rfl

theorem cube_ext {i j : Filler B} (a : ∀ e, i.side e = j.side e) (b : i.image = j.image) :
    i = j := by
  rcases i with ⟨⟨s,_,_,_⟩,v,_⟩
  rcases j with ⟨⟨t,_,_,_⟩,w,_⟩
  have e : s = t := funext a
  change v = w at b
  cases e
  cases b
  rfl

theorem box_side (m : Second A A') (i : Box A) (e : Bool) :
    m.word (i.side e) = (show Box A' from m.box i).side e :=
  (congrArg m.word (A.ends i e).symm).trans
    ((m.second.sides faces₂ i e).trans (A'.ends _ _))

theorem cube_side (m : Third B B') (i : Filler B) (e : Bool) :
    m.grid (i.side e) = (show Filler B' from m.cube i).side e :=
  (congrArg m.grid (B.ends i e).symm).trans
    ((m.third.sides faces₃ i e).trans (B'.ends _ _))
end Tower
end
end WeakUnits.Rewriting.Construction
