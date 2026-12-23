module
public import WeakUnits.TamVertical

@[expose] public section

/-! # Discrete component maps and the lifting formulation of zero truncation -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V : Pre (grid n)}

open Pasting (PartialMap val_eq Truncated)

theorem components (f : Hom X Y) (h : HEquiv (onAxis f p)) :
    Function.Injective (pcMap f p) ∧ Function.Surjective (pcMap f p) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ x =>
      induction b using Quotient.inductionOn with | _ y =>
        exact fun e => h.one (x := x) (y := y) e
  · intro b
    induction b using Quotient.inductionOn with | _ y =>
      obtain ⟨x,e⟩ := h.onto y
      exact ⟨cls X x,e⟩

def rim (l : Nat) : Pasting.Sub (Pasting.simplex l) where
  has d := Miss (simplex d)
  stable u _ h := Miss.pre h (simplex u)

theorem fills (h : Truncated (axis X p)) : Fills X p := by
  intro c l b
  let a : PartialMap (rim l) (axis X p) :=
    ⟨fun d v => b.face (simplex d) v,fun u d v =>
      (b.comm (simplex u) (simplex d) v).symm⟩
  let r : PartialMap (Pasting.full (Pasting.simplex l)) (Pasting.discrete (axis X p).components) :=
    ⟨fun _ _ => c,fun _ _ _ => rfl⟩
  obtain ⟨t,e,f⟩ := h (fun _ _ => trivial) a r
    (PartialMap.ext fun d v => b.fixed (simplex d) v)
  exact ⟨t.val (Arrow.ident l) trivial,val_eq f _ trivial,fun d v =>
    (t.natural (ordinal d) (Arrow.ident l) trivial).symm.trans (val_eq e (ordinal d) v)⟩

end
end WeakUnits.Tamsamani.Coordinates
