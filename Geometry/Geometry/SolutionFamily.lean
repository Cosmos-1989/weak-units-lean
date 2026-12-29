module
public import Geometry.MonicFactorizations
public import Geometry.ConstructModelCategory
public import Geometry.PresentedAdjunction

@[expose] public section

/-! # Small solution families for enriched local equivalences of presheaves -/
namespace WeakUnits.Geometry.Sites.Recognition
open CategoryTheory Limits Opposite MorphismProperty
open Theta
noncomputable section
variable {I : Theta.Cat} {A B X Y : Full I}

open WeakUnits.Geometry.Recognition
variable (P : Presented I)
abbrev Solutions (u : Panel I) := Bounded.Solution P.theory u.part.incl

def square (u : Panel I) (s : Solutions P u) : Box P.tested (seed u) where
  dom := simplicial s.source.obj
  cod := simplicial s.target.obj
  edge := transform s.map
  weak := (P.read_test _).mpr s.tested
  top := transform s.left
  bot := transform s.right
  comm := read_injective s.comm

theorem cover (u : Panel I) (a : simplicial u.part.obj ⟶ X)
    (f : X ⟶ Y) (b : simplicial u.shape.obj ⟶ Y) (h : P.tested f)
    (e : a ≫ f = seed u ≫ b) : ∃ s, (square P u s).Through a f b := by
  obtain ⟨s,p,q,_,_,l,r,d⟩ := Bounded.solution_set P.theory u.part.incl (readMap f)
    ((P.read_test f).mp h) (readMap a) (readMap b) (congrArg readMap e)
  refine ⟨s,maps _ _ p,maps _ _ q,read_injective ?_,read_injective ?_,read_injective ?_⟩
  · exact l
  · exact r
  exact d

def tests : Tests P.tested where
  index := Panel I
  source u := simplicial u.part.obj
  target u := simplicial u.shape.obj
  gen u := seed u
  mono := seed_mono
  generates := right I
  sols := Solutions P
  box := square P
  covers u := cover P u

theorem three : P.tested.HasTwoOutOfThreeProperty := by
  have e : P.tested = (isomorphisms _).inverseImage P.realize := by
    ext A B f
    exact P.test_iff f
  rw [e]
  infer_instance

end
end WeakUnits.Geometry.Sites.Recognition
