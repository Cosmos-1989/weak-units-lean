module
public import WeakUnits.RestoreDiagramMarks

@[expose] public section

/-! # Invariance of the small diagram hypothesis under closure of marks -/
namespace WeakUnits.Rezk.Kan.MG.Closure
open Ordinary (Relative RelFun Change DiagramInverses Zigzag)
noncomputable section
universe u v
variable {C D : Relative.{1,0}} {I : Relative.{u,v}}

variable {F G : RelFun C D}

theorem extend_zigzag (z : Zigzag F G) : Zigzag (extend F) (extend G) := by
  induction z with
  | step t => exact .step ⟨t.val,fun x => contains (t.weak x),t.natural⟩
  | refl _ => exact .refl _
  | rev _ k => exact k.rev
  | join _ _ k l => exact k.join l

def underlying (A : RelFun I (close C)) : RelFun (blank I) C where
  toFun := A.toFun
  weak _ h := False.elim h

theorem close_diagrams {H : RelFun D C} (h : DiagramInverses F H) :
    DiagramInverses (extend F) (extend H) := by
  refine ⟨?_,extend_zigzag h.2⟩
  intro J A
  have t := restore_zigzag (h.1 (blank J) (underlying A))
  have k : good (underlying A) := fun f => A.weak f
  exact t.2 k (t.1.mp k)

end
end WeakUnits.Rezk.Kan.MG.Closure
