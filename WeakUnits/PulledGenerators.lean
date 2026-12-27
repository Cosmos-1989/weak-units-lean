module
public import WeakUnits.RightMapping

@[expose] public section

/-! # Transport of lifting tests along the indexing functor -/

namespace WeakUnits.Theta.Positive
open Site SmallObject
open Pasting (Simp Map SimpIso Arrow TrivialFibration KanObject HEquiv)
noncomputable section
variable {C D : Cat} {X Y Z : Pre C} {S T : Pre D}

namespace Index
variable {W : Wide C} {V : Wide D} (F : Index V W)

def pullTest (i : Test C) : Test D where
  src := i.src.pull F.toFun
  dst := i.dst.pull F.toFun
  inc := i.inc.pull F.toFun
  mono _ := i.mono _

theorem pull_extends (a : Transform X Y) :
    Extends (a.pull F.toFun) T ↔ Extends a (F.rightObj T) := by
  constructor
  · intro k f
    obtain ⟨g,e⟩ := k ((f.pull F.toFun).thenMap (F.eval T))
    refine ⟨fullLift (F := F) g, full_unique ?_⟩
    exact (congrArg (fun u => (a.pull F.toFun).thenMap u) (full_lift (F := F) (X := Y) g)).trans e
  intro k f
  obtain ⟨g,e⟩ := k (fullLift (F := F) f)
  refine ⟨(g.pull F.toFun).thenMap (F.eval T),?_⟩
  exact (congrArg (fun u => (u.pull F.toFun).thenMap (F.eval T)) e).trans
    (full_lift (F := F) (X := X) f)

theorem test_extends (i : Test C) :
    Extends (F.pullTest i).inc T ↔ Extends i.inc (F.rightObj T) :=
  F.pull_extends i.inc

theorem test_valid (i : Test C) (k : TrivialFibration (i.inc.into (F.rightObj T))) :
    TrivialFibration ((F.pullTest i).inc.into T) := F.pulled _ k

end Index

end
end WeakUnits.Theta.Positive
