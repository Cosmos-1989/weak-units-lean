module
public import Geometry.ThetaTopologies
public import Geometry.NamedReduction

@[expose] public section

/-! # Stationary reduction to any chosen family of top cells -/

namespace WeakUnits.Geometry.DiscreteBoundary
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Theta.Direct.Grid.Fibres
open Tamsamani.Fibres
open Tamsamani.Recursive.Essential (Obj DK)
open ComponentsOfSpace (homeomorphism at_vertex)
variable {n m : ℕ} {P Q : Pre (theta n)} {U V : Pre (product n)}
  {X Y : Tamsamani.Space.{0} n}
  {S T : Pre (product 0)} {A B : Tamsamani.Space.{0} 0}
  {K L : Pre (theta 0)}

variable {W : Pasting.Simp} (e : ZerothHomotopy (space W) ≃ₜ cells A)

def project : C(space W, cells A) :=
  ⟨fun x => e (.mk x),e.continuous.comp ZerothHomotopy.isQuotientMap_mk.continuous⟩

def fromComponents : ComponentsOfSpace.labels W ≃ₜ cells A :=
  (homeomorphism W).symm.trans e

theorem from_components (x : space W) :
    fromComponents e (ComponentsOfSpace.label W x) = project e x :=
  congrArg e ((homeomorphism W).symm_apply_apply (.mk x))

theorem any_selection (k : Pasting.Truncated W) (v : Obj A → W.obj 0)
    (w : ∀ i, project e (vertex W (v i)) = i) :
    ∃ s : Fibrewise.Splitting (project e), ∀ i, s.sectionMap i = vertex W (v i) := by
  let u := fromComponents e
  have a (i : Obj A) : u (W.cls (v i)) = i :=
    (congrArg u (at_vertex (v i)).symm).trans ((from_components e _).trans (w i))
  obtain ⟨s,h⟩ := ComponentsOfSpace.fixed_vertices k (fun j => v (u j))
    (fun j => u.injective (a (u j)))
  refine ⟨s.post u (from_components e),fun i => ?_⟩
  exact (h (u.symm i)).trans (congrArg (fun t => vertex W (v t)) (u.apply_symm_apply i))

theorem full_reduction (k : Pasting.Truncated W) :
    Fibrewise.Universal (project e) ∧
    ∀ v : Obj A → W.obj 0, (∀ i, project e (vertex W (v i)) = i) →
      ∃ s : Fibrewise.Splitting (project e), ∀ i, s.sectionMap i = vertex W (v i) := by
  have onto (i : Obj A) : ∃ x, project e (vertex W x) = i := by
    let u := fromComponents e
    have h (c : W.components) : ∃ x, W.cls x = c := by
      obtain ⟨x⟩ := c
      exact ⟨x,rfl⟩
    obtain ⟨x,g⟩ := h (u.symm i)
    exact ⟨x,(from_components e _).symm.trans
      ((congrArg u ((at_vertex x).trans g)).trans (u.apply_symm_apply i))⟩
  obtain ⟨v,w⟩ := Classical.skolem.mp onto
  obtain ⟨s,_⟩ := any_selection e k v w
  exact ⟨s.universal,any_selection e k⟩

end
end WeakUnits.Geometry.DiscreteBoundary
