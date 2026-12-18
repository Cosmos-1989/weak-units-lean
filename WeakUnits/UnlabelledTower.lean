module
public import WeakUnits.LabelledSubstitution

@[expose] public section

/-! # The tower with all labels forgotten is terminal for substitutions -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

namespace Tower

variable {g : Transform X Y} {k : Transform Y Z}

abbrev star := (discrete (theta 4) Unit).const

def erase (X : Pre (theta 4)) : Transform X star :=
  ⟨fun _ => ⟨fun _ => (),fun _ _ => rfl⟩,fun _ _ => rfl⟩

def unique (K : SetPre (theta 4)) : NatMap K (star.level 0) := ⟨fun _ => (),fun _ _ => rfl⟩

def terminalEdges : Paths star := ⟨unique _,⟨rfl,fun _ => rfl⟩⟩
def terminalBoxes : Plane terminalEdges := ⟨unique _,⟨rfl,fun _ => rfl⟩⟩
def terminalCubes : Space terminalBoxes := ⟨unique _,⟨rfl,fun _ => rfl⟩⟩

def terminal : Tower star := ⟨terminalEdges,terminalBoxes,terminalCubes⟩

theorem one_first (u v : First X star) : u = v :=
  Map₁.ext (funext fun _ => rfl) (funext fun _ => rfl)

theorem one_second (u v : Second A terminalEdges) : u = v := by
  have k := one_first (drop₁ u) (drop₁ v)
  apply second_ext k
  funext i
  change Box A at i
  refine box_ext (A := terminalEdges) (i := u.box i) (j := v.box i) ?_ rfl
  intro e
  exact (box_side u i e).symm.trans
    ((congrArg (fun p : First X star => p.word (i.side e)) k).trans (box_side v i e))

theorem one_third (u v : Third B terminalBoxes) : u = v := by
  have k := one_second (drop₂ u) (drop₂ v)
  apply third_ext k
  funext i
  change Filler B at i
  refine cube_ext (B := terminalBoxes) (i := u.cube i) (j := v.cube i) ?_ rfl
  intro e
  exact (cube_side u i e).symm.trans
    ((congrArg (fun p : Second A terminalEdges => p.grid (i.side e)) k).trans (cube_side v i e))

def erase₁ (X : Pre (theta 4)) : First X star := onEdges (erase X)

def erase₂ (A : Paths X) : Second A terminalEdges :=
  onBoxes (g := erase X) (A := A) (A' := terminalEdges) rfl

def erase₃ (B : Plane A) : Third B terminalBoxes :=
  onCubes (c := (show Commutes₁ A terminalEdges (erase X) from rfl))
    (B := B) (B' := terminalBoxes) rfl
end Tower
end
end WeakUnits.Rewriting.Construction
