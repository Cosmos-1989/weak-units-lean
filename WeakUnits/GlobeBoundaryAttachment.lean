module
public import WeakUnits.UniversalPairTest
public import WeakUnits.EnrichedAttachment

@[expose] public section

/-! # The restricted top globe is the union of two lower globes meeting in their entire boundary -/

namespace WeakUnits.Theta
open Site
noncomputable section
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
  {z : C.Obj} {n : Nat}

namespace UniversalPair
open Collapse

abbrev disk (n : Nat) := yo (C := theta n) (topGlobe n).obj
abbrev rim (n : Nat) := (Support.thetaSystem n).proper (topGlobe n).obj
abbrev edge (n : Nat) := (rim n).embed
def face (n : Nat) (e : Bool) : NatMap (disk n) (skeleton n) :=
  yoneda _ ((generator n).side e)

theorem embedded (n : Nat) (e : Bool) : SmallObject.Mono (face n e).const := by
  intro x k u v l
  apply (Reduction.inclusion n).faithful
  exact (Support.thetaSystem (n+1)).mono ((topRim n).embedded e) l

theorem cover {x : (theta n).Obj} (f : (skeleton n).obj x) :
    ∃ e, ∃ g : (disk n).obj x, (face n e).app g = f := by
  have l := (height (n+1)).source f ((thetaBasis n).included x)
  obtain ⟨e,g,h⟩ := (topRim n).cover f (((topRim n).border f).mp l)
  obtain ⟨a,rfl⟩ := (Reduction.inclusion n).full g
  exact ⟨e,a,h⟩

theorem intersection {x : (theta n).Obj} {f g : (disk n).obj x} :
    (face n false).app f = (face n true).app g ↔ f = g ∧ (rim n).has f := by
  constructor
  · intro h
    obtain ⟨u,v⟩ := ((topRim n).meet ((Reduction.top n).i.map f)
      ((Reduction.top n).i.map g)).mp h
    exact ⟨(Reduction.inclusion n).faithful u,
      ((Support.thetaSystem n).proper_iff f).mpr fun k => v ((GlobeFaces.include_active n f).mpr k)⟩
  rintro ⟨rfl,k⟩
  exact (generator n).agree f (((Support.thetaSystem n).proper_iff f).mp k)

theorem attachment (n : Nat) :
    SmallObject.Attachment (edge n).const (edge n).const (face n false).const (face n true).const := by
  refine ⟨Transform.ext fun _ _ a => intersection.mpr ⟨rfl,a.property⟩,embedded n true,?_,?_,?_⟩
  · intro x k f
    obtain ⟨e,g,h⟩ := cover (n := n) (x := x) f
    cases e
    · exact Or.inr ⟨g,h⟩
    exact Or.inl ⟨g,h⟩
  · intro x k f g h
    exact ⟨⟨f,(intersection.mp h).2⟩,rfl⟩
  intro x k f g h _
  exact embedded n false x k h

end UniversalPair

end
end WeakUnits.Theta
