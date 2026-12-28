module
public import WeakUnits.ChosenContraction
public import WeakUnits.SimplicialComponents

@[expose] public section

/-! # A stationary reduction of a zero-type to any chosen representatives -/

namespace WeakUnits.Pasting
open Cylinder (const)
open Fillers (inc)
variable {X Y : Simp} {p : Map X Y}

/-- A system of representatives need only split the map on vertices.
All its vertices can be held fixed during a single fibrewise homotopy. -/
theorem Truncated.with_vertices (k : Truncated X) (u : X.components → X.obj 0)
    (h : ∀ i, X.cls (u i) = i) :
    ∃ c : Contraction X.quotient, ∀ i, c.sectionMap.app (m := 0) i = u i := by
  let s : Map (discrete X.components) X :=
    ⟨fun {m} i => X.constant (u i) m,fun f i => (X.constant_natural (u i) f).symm⟩
  have e {m} (i : X.components) : X.quotient.app (s.app (m := m) i) = i :=
    (X.quotient.natural (Arrow.drop m) (u i)).trans ((X.quotient_zero (u i)).trans (h i))
  obtain ⟨c,p⟩ := TrivialFibration.with_section k s e
  exact ⟨c,fun i => (congrArg (fun f => Map.app f (m := 0) i) p).trans (X.constant_zero _)⟩

end WeakUnits.Pasting
