module
public import Geometry.OneTypeDetection
public import Geometry.VertexTrack
public import Geometry.RelativeTracks
public import WeakUnits.FibreInclusionTest
public import WeakUnits.CylinderTest

@[expose] public section

/-! # Realization of the fixed vertex in a based nullhomotopy -/
namespace WeakUnits.Geometry.Holonomy
open CategoryTheory Opposite
open scoped Simplicial unitInterval
noncomputable section
open Pasting Pasting.Fillers
open Bar.Diagram.Base
variable {X Z : Pasting.Simp} {f : Pasting.Map X Z}

def BasedNull (f : Pasting.Map X Z) (x : X.obj 0) :=
  (realize f).hom.HomotopicRel (ContinuousMap.const _ (vertex Z (f.app x))) {vertex X x}

theorem BasedNull.forget {x : X.obj 0} (h : BasedNull f x) :
    (realize f).hom.Nullhomotopic := ⟨_,h.homotopic⟩

theorem realize_based (x : X.obj 0)
    (H : Pasting.Homotopy ((terminate X).thenMap (basepoint (f.app x))) f)
    (v : ∀ (n : ℕ) (u : Arrow n 1), H.run (X.constant x n) u = Z.constant (f.app x) n) :
    BasedNull f x := by
  let a := (terminate X).thenMap (basepoint (f.app x))
  have e : (realize a).hom = ContinuousMap.const _ (vertex Z (f.app x)) :=
    ContinuousMap.ext (Tracks.constant_value a _ (fun _ => rfl))
  unfold BasedNull
  rw [← e]
  apply ContinuousMap.HomotopicRel.symm
  refine ⟨⟨Tracks.homotopy H,?_⟩⟩
  intro t y h
  obtain rfl : y = vertex X x := h
  change Tracks.tracks H (vertex X x) t = realize a (vertex X x)
  let w := vertex (Pasting.discrete Unit) ()
  have d := Tracks.fixed H (basepoint x) (basepoint (f.app x)) (fun n _ u => v n u) w t
  rw [Tracks.constant_value (basepoint x) x (fun _ => rfl),
    Tracks.constant_value (basepoint (f.app x)) (f.app x) (fun _ => rfl)] at d
  exact d.trans (Tracks.constant_value a (f.app x) (fun _ => rfl) _).symm

end
end WeakUnits.Geometry.Holonomy
