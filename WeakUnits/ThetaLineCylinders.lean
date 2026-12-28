module
public import WeakUnits.HorizontalThetaLine

@[expose] public section

/-! # The two cylinder ends give objectwise deformation retracts on Θ₁ -/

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

def joint (i x y : Fin 2) : Fin 2 :=
  if i = 0 then (if x ≤ y then x else y) else (if x ≤ y then y else x)

def blend (i : Fin 2) (t s : Delta k 1) : Delta k 1 where
  app x := joint i (t.app x) (s.app x)
  mono x y d := by
    have a := t.mono x y d
    have b := s.mono x y d
    unfold joint; split <;> split <;> first | omega | split <;> omega

theorem absorb (i : Fin 2) (s : Delta k 1) : blend i (atTime i k) s = atTime i k := by
  apply Delta.ext
  intro x
  change joint i i (s.app x) = i
  unfold joint; split <;> split <;> first | omega | split <;> omega

theorem begin_blend (i : Fin 2) (t : Delta k 1) :
    blend i t (atTime i k) = atTime i k := by
  apply Delta.ext
  intro x
  change joint i (t.app x) i = i
  unfold joint; split <;> split <;> first | omega | split <;> omega

theorem end_blend (i : Fin 2) (t : Delta k 1) :
    blend i t (atTime (if i = 0 then 1 else 0) k) = t := by
  apply Delta.ext
  intro x
  let j : Fin 2 := if i = 0 then 1 else 0
  change joint i (t.app x) j = t.app x
  unfold j
  unfold joint; split <;> split <;> first | omega | split <;> omega

theorem run {f g : Hom A B} (d : Hom (cylinder A) B) (i : Fin 2)
    (l : evaluate d i = g) (r : evaluate d (if i = 0 then 1 else 0) = f) :
    Homotopic f g := by
  rcases MG.two i with rfl|rfl
  · exact (Homotopic.of_edge d l r).symm
  exact Homotopic.of_edge d r l

def pushEnd (U : Part A) (i : Fin 2) : Hom (cylinder A) (tube U i).obj :=
  ⟨fun x => ⟨(atTime i _,x.2),.inr rfl⟩,fun _ _ _ => rfl⟩

def adjust (U : Part A) (i : Fin 2) : Hom (cylinder (tube U i).obj) (tube U i).obj where
  app x := ⟨(blend i x.2.val.1 x.1,x.2.val.2),
    Or.imp_right (fun e => (congrArg (fun t => blend i t x.1) e).trans (absorb i x.1)) x.2.property⟩
  nat _ _ _ := rfl

theorem tubeEquiv (U : Part A) (i : Fin 2) : Invertible (incl (tube U i)) :=
  ⟨pushEnd U i,run (adjust U i) i
    (Hom.ext fun _ => Subtype.ext (Prod.ext (begin_blend _ _) rfl))
    (Hom.ext fun _ => Subtype.ext (Prod.ext (end_blend _ _) rfl)),
    run (A := cylinder A) ⟨fun x => (blend i x.2.1 x.1,x.2.2),fun _ _ _ => rfl⟩ i
      (Hom.ext fun _ => Prod.ext (begin_blend _ _) rfl)
      (Hom.ext fun _ => Prod.ext (end_blend _ _) rfl)⟩

end Line

end
end WeakUnits.Rezk.Kan.Basis
