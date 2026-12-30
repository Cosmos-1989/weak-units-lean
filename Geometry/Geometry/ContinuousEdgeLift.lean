module
public import Geometry.FrameHomotopy
public import Geometry.RelativePaths
public import WeakUnits.AdjustEdge

@[expose] public section

/-! # Strict simplicial lifts from continuous lifts up to homotopy relative to the endpoints -/
namespace WeakUnits.Geometry.RelativePaths
open CategoryTheory Opposite
open scoped Simplicial unitInterval
open Pasting Holonomy
open Pasting.Arc (atEnd)
noncomputable section
variable {X Y : Pasting.Simp} {p : Pasting.Map X Y}
    {e : Fin 2 → X.obj 0} {u : Y.obj 1}

def UpToHomotopy (p : Pasting.Map X Y) (e : Fin 2 → X.obj 0) (u : Y.obj 1) : Prop :=
  ∃ q : Path (vertex X (e 0)) (vertex X (e 1)),
    ((realize p).hom.comp q.toContinuousMap).HomotopicRel (segment u).toContinuousMap {0,1}

theorem up_to (s : ContinuousSolution p e u) : UpToHomotopy p e u := by
  obtain ⟨q,h⟩ := s
  have d : (realize p).hom.comp q.toContinuousMap = (segment u).toContinuousMap :=
    ContinuousMap.ext h
  exact ⟨q,by rw [d]; exact .refl _⟩

theorem strict_lift (k : KanFibration p) (h : ∀ j, p.app (e j) = atEnd u j)
    (s : UpToHomotopy p e u) :
    ∃ w : X.obj 1, (∀ j, atEnd w j = e j) ∧ p.app w = u := by
  obtain ⟨q,m⟩ := s
  let d := frames k (e 0)
  obtain ⟨v,t,w⟩ := Arc.lift k u 1 (e 1) (h 1)
  have j := d.along k v
  rw [t,w] at j
  have z : p.app (atEnd v 0) = p.app (e 0) :=
    (Arc.natural p v 0).trans ((congrArg (fun r => atEnd r 0) w).trans (h 0).symm)
  have l : Arc.Rel p (e 0) (atEnd v 0) :=
    d.faithful rfl z ((d.along_homotopy k q u m).trans j.symm)
  obtain ⟨r,r₀,r₁,a⟩ := Arc.adjust k (u := v) l.symm (Arc.Rel.of_eq t)
  refine ⟨r,?_,a.trans w⟩
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact r₀
  · exact r₁

end
end WeakUnits.Geometry.RelativePaths
