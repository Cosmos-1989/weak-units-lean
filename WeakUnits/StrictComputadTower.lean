module
public import WeakUnits.FreeStrictExtension
public import WeakUnits.ComputadSegal

@[expose] public section

/-! # The three universal properties in a single category of strict nerves -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Strings Collapse
variable {P : Rules} {Z : Three P} (C : Computad Z)
theorem strict_zero : StrictSegal (Support.thetaSystem 4) C.zero :=
  fun x => theta_constant 4 x _

theorem strict_one : StrictSegal (Support.thetaSystem 4) C.one :=
  Reduction.raise_strict (Reduction.raise_strict
    (Reduction.raise_strict (Interval.ordinary_strict C.graph.paths)))

theorem strict_two : StrictSegal (Support.thetaSystem 4) C.two :=
  Reduction.raise_strict (Reduction.raise_strict C.strict₂)

theorem strict_three : StrictSegal (Support.thetaSystem 4) C.three :=
  Reduction.raise_strict C.strict₃

theorem free_first : FreeExtension faces₁ C.first.inc C.first.generator
    (fun i e => if e then C.graph.dst i else C.graph.src i) := by
  have v := C.first.freeExtension faces₁ C.strict_one
  exact (show C.first.side faces₁ = _ from funext fun i => funext (C.edge_ends i)) ▸ v

theorem free_second : FreeExtension faces₂ C.second.inc C.second.generator C.box_end :=
  C.second.freeExtension faces₂ C.strict_two

theorem free_third : FreeExtension faces₃ C.third.inc C.third.generator C.cube_end :=
  C.third.freeExtension faces₃ C.strict_three

end WeakUnits.Rewriting.Computad
