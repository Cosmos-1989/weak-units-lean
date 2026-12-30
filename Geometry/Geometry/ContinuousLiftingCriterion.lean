module
public import Geometry.VertexSeparation

@[expose] public section

/-! # Continuous, relative-homotopy and strict lifting are equivalent for every Kan fibration -/
namespace WeakUnits.Geometry.RelativePaths
open CategoryTheory Opposite
open scoped Simplicial unitInterval
open Pasting Holonomy
open Pasting.Arc (atEnd)
noncomputable section
variable {X Y : Pasting.Simp} {p : Pasting.Map X Y}
    {e : Fin 2 → X.obj 0} {u : Y.obj 1}

theorem endpoints (s : UpToHomotopy p e u) : ∀ j, p.app (e j) = atEnd u j := by
  obtain ⟨q,h⟩ := s
  have z (x : X.obj 0) : realize p (vertex X x) = vertex Y (p.app x) :=
    atSimplex_map p x _
  intro j
  apply VertexLabels.injective Y
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact (z _).symm.trans ((congrArg (realize p) q.source.symm).trans
      ((h.fst_eq_snd (.inl rfl)).trans (segment u).source))
  · exact (z _).symm.trans ((congrArg (realize p) q.target.symm).trans
      ((h.fst_eq_snd (.inr rfl)).trans (segment u).target))

theorem homotopy_iff (k : KanFibration p) :
    UpToHomotopy p e u ↔ ∃ w : X.obj 1, (∀ j, atEnd w j = e j) ∧ p.app w = u :=
  ⟨fun s => strict_lift k (endpoints s) s,fun ⟨_,h,s⟩ => up_to (of_edge h s)⟩

theorem continuous_iff (k : KanFibration p) :
    ContinuousSolution p e u ↔ ∃ w : X.obj 1, (∀ j, atEnd w j = e j) ∧ p.app w = u :=
  ⟨fun s => (homotopy_iff k).mp (up_to s),fun ⟨_,h,s⟩ => of_edge h s⟩

theorem relative_iff (k : KanFibration p) :
    UpToHomotopy p e u ↔ ContinuousSolution p e u :=
  (homotopy_iff k).trans (continuous_iff k).symm

end
end WeakUnits.Geometry.RelativePaths
