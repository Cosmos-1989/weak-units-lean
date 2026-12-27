module
public import Geometry.SupportPullbacks
public import Geometry.ComponentTests

@[expose] public section

/-! # Strictly fixing two endpoints before or after realization -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive
open Pasting (HEquiv)
open ComponentsOfSpace

namespace Endpoints
open SupportChart
variable {X Y : Pasting.Simp}
variable (l r : Pasting.Map X Y) (a b : Y.obj 0)

def equalizer : Pasting.Sub X where
  has z := l.app z = Y.constant a _ ∧ r.app z = Y.constant b _
  stable f z h :=
    ⟨(l.natural f z).trans ((congrArg (Y.act f) h.1).trans (Y.constant_natural _ _)),
      (r.natural f z).trans ((congrArg (Y.act f) h.2).trans (Y.constant_natural _ _))⟩

def fixed : Set (space X) :=
  {z | realize l z = vertex Y a ∧ realize r z = vertex Y b}

theorem range : Set.range (realize (equalizer l r a b).incl) = fixed l r a b := by
  ext z
  obtain ⟨n,s,p,rfl⟩ := simplex_surjective z
  obtain ⟨m,f,q,d,h⟩ := supported p
  rw [through_face h d]
  change _ ↔ realize l _ = _ ∧ realize r _ = _
  rw [atSimplex_map,atSimplex_map,vertex_iff h d,vertex_iff h d]
  change l.app (face s f) = _ ∧ r.app (face s f) = _ ↔ _
  unfold face
  rw [l.natural,r.natural]

def compare : space (equalizer l r a b).toSimp ≃ₜ fixed l r a b :=
  identify _ (range l r a b)

theorem closed : IsClosed (fixed l r a b) := by
  rw [← range]
  exact (embedding _).isClosed_range

theorem compare_val (z) :
    (compare l r a b z).val = realize (equalizer l r a b).incl z := rfl

def classes : ZerothHomotopy (fixed l r a b) ≃ₜ labels (equalizer l r a b).toSimp :=
  (Based.componentIso (compare l r a b).symm.toHomotopyEquiv).trans
    (ComponentsOfSpace.homeomorphism _)

theorem classes_vertex (z : (equalizer l r a b).toSimp.obj 0) :
    classes l r a b (.mk (compare l r a b (vertex _ z))) =
      (equalizer l r a b).toSimp.cls z := by
  change label _ ((compare l r a b).symm (compare l r a b _)) = _
  rw [Homeomorph.symm_apply_apply,at_vertex]

end Endpoints

end
end WeakUnits.Geometry
