module
public import WeakUnits.TopInputFamily

@[expose] public section

/-! # Lifting over the full lower skeleton reduces to the highest globe -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}

variable {a b c : (siteCat n).Obj} {Y : Pre (siteCat n)}
namespace TopInputs
variable {m k : Nat} {s : Label ((bound n).sk c) (Y.level m)}
open Pasting (Sub PartialMap val_eq)
variable {K : Simp} {U V : Sub K} (r : c ≠ (siteCat n).pt)
    {d : PartialMap V (space ((bound n).sk c) Y)}

variable {i : Pasting.Below U V}

include r in
theorem lifts (h : SegalFibrant (system n) Y)
    (q : Pasting.Lifts (evaluate Y ((bound n).sk (peak n))) i) :
    Pasting.Lifts (evaluate Y ((bound n).sk c)) i := by
  intro a d e
  have E (f : Port c) :
      (a.post (Y.act f.val)).post (evaluate Y ((bound n).sk (peak n))) =
        (d.post (((bound n).right Y).act f.val)).restr i := by
    apply PartialMap.ext
    intro m t b
    exact (((bound n).unit Y).natural f.val (a.val t b)).trans
      (congrArg (((bound n).right Y).act f.val).app (val_eq e t b))
  have Q (f : Port c) := q _ _ (E f)
  let F : Family d :=
    ⟨fun f => Classical.choose (Q f),fun f => (Classical.choose_spec (Q f)).2⟩
  have l : a.post (evaluate Y (union c)) = (F.assemble r).restr i := by
    apply PartialMap.ext
    intro m t b
    apply Label.ext
    intro x f v
    by_cases k : low n x
    · exact (Label.at_eq (val_eq e t b) f ((bound n).source f k)).trans
        (F.low_value r t _ f ((bound n).source f k)).symm
    obtain ⟨rfl,u⟩ := (inputs r f k).mp v
    exact (val_eq (Classical.choose_spec (Q ⟨f,u⟩)).1 t b).symm.trans
      ((F.values t _).on_top r ⟨f,u⟩).symm
  have j : TrivialFibration (evaluate Y (union c)) :=
    ((exact_mapping (top (union c))).mpr (enlarged h c)).evaluate_trivial
  obtain ⟨u,z,w⟩ := j i a _ l
  exact ⟨u,z,PartialMap.ext fun t v => Label.ext fun f k =>
    (Label.at_eq (val_eq w t v) f (.inr k)).trans (F.low_value r t v f k)⟩

end TopInputs
end
end WeakUnits.Theta.Positive.PureSite
