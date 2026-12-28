module
public import Geometry.TruncatedSpaces
public import WeakUnits.ChosenVertices

@[expose] public section

/-! # Reducing a zero-type while fixing a prescribed point in every component -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial unitInterval
noncomputable section
open ComponentsOfSpace

namespace ComponentsOfSpace
variable {X : Pasting.Simp}

theorem fixed_vertices (k : Pasting.Truncated X) (u : X.components → X.obj 0)
    (h : ∀ i, X.cls (u i) = i) :
    ∃ s : Fibrewise.Splitting (label X), ∀ i, s.sectionMap i = vertex X (u i) := by
  obtain ⟨c,e⟩ := k.with_vertices u h
  refine ⟨(Fibrewise.realize_split c).post (discreteHomeo (labels X)) quotient_value,?_⟩
  intro i
  change realize c.sectionMap (vertex (Pasting.discrete X.components) i) = _
  exact (atSimplex_map (n := 0) c.sectionMap i _).trans (congrArg (vertex X) (e i))

/-- This includes the empty case and contains no choice of a basepoint
in the total space. The chosen labels specify all centres at once. -/
theorem fixed_labels {J : Type} (k : Pasting.Truncated X) (v : J → X.obj 0)
    (b : Function.Bijective (fun j => X.cls (v j))) :
    ∃ s : Fibrewise.Splitting (label X), ∀ j, s.sectionMap (X.cls (v j)) = vertex X (v j) := by
  let e := Equiv.ofBijective _ b
  obtain ⟨s,r⟩ := fixed_vertices k (v ∘ e.symm) e.apply_symm_apply
  exact ⟨s,fun j => (r (e j)).trans (congrArg (vertex X ∘ v) (e.symm_apply_apply j))⟩

end ComponentsOfSpace

end
end WeakUnits.Geometry
