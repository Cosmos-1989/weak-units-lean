module
public import WeakUnits.HeadPullback

@[expose] public section

/-! # Base change of a trivial fibration in the left leg of a pullback -/
namespace WeakUnits.Pasting
open Fillers
variable {W X Y Z : Simp}
namespace Fork
variable {a : Map W X} {b : Map X Y} {u : Map Z Y}

def alongLeft (a : Map W X) (b : Map X Y) (u : Map Z Y) :
    Map (obj (a.thenMap b) u) (obj b u) :=
  pair ((first _ _).thenMap a) (last _ _) (fun t => t.meet)

theorem alongLeft_trivial (h : TrivialFibration a) :
    TrivialFibration (alongLeft a b u) := by
  intro L U V i p q e
  obtain ⟨v,l,r⟩ := h i (p.post (first _ _)) (q.post (first _ _))
    (PartialMap.ext fun x w => congrArg Pair.fst (val_eq e x w))
  have j : v.post (a.thenMap b) = (q.post (last _ _)).post u :=
    PartialMap.ext fun x w => (congrArg b.app (val_eq r x w)).trans (q.val x w).meet
  exact ⟨make v (q.post (last _ _)) j,
    PartialMap.ext fun x w => Pair.ext (val_eq l x w)
      (congrArg Pair.snd (val_eq e x w)).symm,
    PartialMap.ext fun x w => Pair.ext (val_eq r x w) rfl⟩

end Fork
end WeakUnits.Pasting
