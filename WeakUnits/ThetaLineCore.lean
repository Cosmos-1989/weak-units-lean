module
public import WeakUnits.ThetaLineMapping

@[expose] public section

/-! # The active image on Θ₁ is the interval between the extreme vertices -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section

namespace Line
open Theta (theta Pre Transform horizontal includeArrow InjectiveFibrant)
variable {m n k l : Nat} {L K M : Simp} {A B X Y : Space.{0} 1}
  {R S T : Pre (theta 1)}

open Theta.Support (thetaSystem)

abbrev support := thetaSystem 1
abbrev core (m : Nat) := support.core (line m)

theorem image_line {x y : (theta 1).Obj} (f : (theta 1).hom x y) :
    support.image f = line f.outer.span := by
  let a := includeArrow (theta 0) f.outer.norm
  let b := includeArrow (theta 0) (Arrow.shift f.outer.first
    (Nat.le_trans (Nat.le_of_eq f.outer.endpoint) f.outer.last_le))
  have h : support.active (x := x) (y := line f.outer.span) a :=
    ⟨⟨f.outer.norm_first,rfl⟩,fun _ _ _ => trivial⟩
  have k : support.inert (x := line f.outer.span) (y := y) b :=
    ⟨fun _ _ => rfl,fun _ _ _ => trivial⟩
  have e : (theta 1).mul (x := x) (y := line f.outer.span) (z := y) a b = f :=
    Theta.Hom.ext f.outer.factor (fun _ _ _ _ => rfl)
  exact (congrArg (fun t : (theta 1).hom x y => support.image t) e.symm).trans
    (support.image_factor h k).1

theorem short (f : Arrow n m) {k : Nat} :
    (CSS.spine m).has (p := (n,())) (k := k) (Coordinates.simplex f) ↔ f.span ≤ 1 := by
  constructor
  · intro h
    have e : f.last ≤ f.first + 1 := h (Fin.last n) 0
    unfold Arrow.span
    omega
  intro h i j
  have a := f.high i.val (Nat.le_of_lt_succ i.isLt)
  have b := f.low j.val (Nat.le_of_lt_succ j.isLt)
  change f.atV i.val _ ≤ f.atV j.val _ + 1
  unfold Arrow.span at h
  omega

theorem membership {x : (theta 1).Obj} (f : (theta 1).hom x (line m)) {k : Nat} :
    (core m).has (x := x) f ↔
      (CSS.spine m).has (p := (x.len,())) (k := k) (Coordinates.simplex f.outer) := by
  change support.globe (support.image f) ↔ _
  erw [image_line f,short f.outer]
  exact ⟨fun h => h.1,fun h => ⟨h,fun _ => trivial⟩⟩

end Line

end
end WeakUnits.Rezk.Kan.Basis
