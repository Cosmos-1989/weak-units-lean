module
public import WeakUnits.LoopObstruction

@[expose] public section

/-! # Detecting nullhomotopy by the loop action at a single vertex -/
namespace WeakUnits.Bar.Diagram.Base
open Ordinary Pasting Pasting.Fillers
open Arc (fibre)
variable {X Y Z : Simp}

/-- The source need only be connected by edge zigzags. The path-space
truncation is needed only at the image of the chosen vertex. -/
theorem null_iff_loops (f : Map X Z) (x : X.obj 0) (h : ∀ t, X.cls x = X.cls t)
    (k : KanObject Z) (z : Truncated (between (f.app x) (f.app x))) :
    Homotopic f ((terminate X).thenMap (basepoint (f.app x))) ↔ NullLoops f x := by
  let y := f.app x
  let p := Fork.last (finish y) f
  let u := resting f x
  have b : KanFibration (finish y) := finish_kan k y
  have r : KanFibration p := MappingPath.right_kan b
  constructor
  · intro m
    exact TrivialAction.fixed ((action_iff b m).mpr (constant_action _ y)) u
  intro v
  have d : Truncated (fibre p (p.app u)).toSimp :=
    Truncated.pull (Over.kan p r x) (MappingPath.first_equiv x) z
  obtain ⟨s,e⟩ := TrivialFibration.lift_map (FixedByLoops.trivial v r h d) (identity _)
  exact (tracks_section (s.thenMap (component u).incl) e).symm

theorem any_constant (f : Map X Z) (x : X.obj 0)
    (m : ∃ y : Z.obj 0, Homotopic f ((terminate X).thenMap (basepoint y)))
    (k : KanObject Z) : NullLoops f x := by
  obtain ⟨y,g⟩ := m
  exact TrivialAction.fixed ((action_iff (finish_kan k (f.app x)) g).mpr
    (constant_action _ y)) (resting f x)

end WeakUnits.Bar.Diagram.Base
