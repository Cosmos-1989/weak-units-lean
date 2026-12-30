module
public import WeakUnits.LoweredGeneratorAction
public import WeakUnits.ComputadSubstitutions

@[expose] public section

/-! # From strict nerve maps to substitutions in the partition models -/
namespace WeakUnits.Rewriting.Computad
open Theta Theta.Site Theta.Collapse Theta.NerveStep
noncomputable section
variable {P P' : Rules} {Z : Three P} {Z' : Three P'}
    {C : Computad Z} {D : Computad Z'}
/-- Recover all three substitutions from the four-dimensional
nerve maps. The given maps themselves are recovered after raising. -/
theorem read_substitution {o : C.graph.Obj → D.graph.Obj}
    {e : P.Edge → P'.Edge} {j : P.Box → P'.Box} {k : Z.shape.Box → Z'.shape.Box}
    {p : NatMap C.one D.one} {q : NatMap C.two D.two} {r : NatMap C.three D.three}
    (a : C.first.Subst D.first (discreteMap _ o) e p)
    (b : C.second.Subst D.second p j q) (c : C.third.Subst D.third q k r) :
    ∃ m : Map₃ C D, m.obj = o ∧ m.edge = e ∧ m.box = j ∧ m.cube = k ∧
      m.one = p ∧ m.two = q ∧ m.three = r := by
  let u := discreteMap (theta 1) o
  obtain ⟨v,d,rfl⟩ := Subst.at_height (s := C.pathStep.raise.raise)
    (t := D.pathStep.raise.raise) (a := (u.pull (Reduction.top 1).r).pull (Reduction.top 2).r)
    (j := e) (p := p) a
  obtain ⟨x,h,rfl⟩ := Subst.at_height₂ (s := C.pathStep) (t := D.pathStep)
    (a := u) (j := e) (p := v) d
  obtain ⟨y,g,rfl⟩ := Subst.at_height₂ (s := C.planeStep) (t := D.planeStep)
    (a := x.pull (Reduction.top 1).r) (j := j) (p := q) b
  obtain ⟨z,w,rfl⟩ := Subst.at_height (s := C.spaceStep) (t := D.spaceStep)
    (a := y.pull (Reduction.top 2).r) (j := k) (p := r) c
  exact ⟨⟨⟨⟨o,e,x,h⟩,j,y,g⟩,k,z,w⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end
end WeakUnits.Rewriting.Computad
