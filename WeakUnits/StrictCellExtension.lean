module
public import WeakUnits.DiscreteRestriction

@[expose] public section

/-! # Discrete Segal tests give unique set-valued extensions -/
namespace WeakUnits.Theta
open Site
namespace DiscreteTarget
open Pasting (Arrow Map Simp functions TrivialFibration)
variable {X Y : Simp} {D : Type} {n : Nat}

open Positive.Entire
variable {K L : SetPre (theta n)} {A : Part K}

theorem uniqueOn (h : SegalTest A (full _)) (k : StrictSegal (Support.thetaSystem n) L) :
    UniqueOn L A (full _) := by
  have v : TrivialFibration (restrictMap L.const (top A)) := SegalTest.trivial h (top A) (segal k)
  refine ⟨top A,?_,?_⟩
  · intro a
    obtain ⟨q,e⟩ := extend_level (m := 0) v a.map
    exact ⟨(show NatMap K L from q).label,Label.ext fun {x} s b =>
      congrArg (fun m : NatMap A.asPre L => m.app (x := x) ⟨s,b⟩) e⟩
  intro a b e
  have t : a.map.const = b.map.const := by
    refine unique_of_trivial ((Core.restrict_iff _).mpr v) ?_
    exact Transform.ext fun x _ s => Label.at_eq e s.val s.property
  exact Label.ext fun {x} s g =>
    congrArg (fun q : Transform (full K).asPre.const L.const => (q.val x).app (m := 0) ⟨s,g⟩) t
end DiscreteTarget
end WeakUnits.Theta
