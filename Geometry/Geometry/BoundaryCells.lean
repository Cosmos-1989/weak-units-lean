module
public import Geometry.BoundarySpaces

@[expose] public section

/-! # Topological path components and strict cells with prescribed boundary -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site ComponentsOfSpace

namespace Boundary
variable {n : ℕ} {N : SetPre (theta n)} {T : Pre (theta (n+1))}
variable (a : Transform N.const (T.pull (Reduction.top n).i)) (p : TopPair N)

abbrev region := fixed (topRim n) T (TopPair.labelled p a)

abbrev fibre := (topRim n).fibre T (TopPair.labelled p a)

def cells : TopCat := @TopCat.of (TopPair.Cells (assigned a).pi (assignedLower a) p) ⊥

instance : DiscreteTopology (cells a p) := ⟨rfl⟩

def identify : labels (fibre a p) ≃ₜ cells a p :=
  Equiv.toHomeomorphOfDiscrete
    (Equiv.ofBijective (TopPair.realize a p) (TopPair.bijection a p))

/-- Top-dimensional arrows are the path components of a subspace of
the realization of the top globe, with its actual subspace topology. -/
def classify : ZerothHomotopy (region a p) ≃ₜ cells a p :=
  (labelsOfFibre _ _ _).trans (identify a p)

theorem classify_mk (u : (fibre a p).obj 0) :
    classify a p (.mk (compare (topRim n) T (TopPair.labelled p a) (vertex _ u))) =
      TopPair.realize a p ((fibre a p).cls u) :=
  congrArg (identify a p) (labelled_vertex _ _ _ u)

def project : C(region a p,cells a p) :=
  ⟨fun x => classify a p (.mk x),
    (classify a p).continuous.comp ZerothHomotopy.isQuotientMap_mk.continuous⟩

theorem project_eq (x : region a p) :
    project a p x = identify a p (label _ ((compare (topRim n) T (TopPair.labelled p a)).symm x)) :=
  rfl

theorem same_cell (x y : region a p) :
    project a p x = project a p y ↔ Joined x y := by
  constructor
  · intro h
    have e : ZerothHomotopy.mk x = ZerothHomotopy.mk y := (classify a p).injective h
    exact Quotient.exact e
  rintro ⟨path⟩
  exact congrArg (classify a p) (ZerothHomotopy.sound path)

end Boundary

namespace Fibrewise.Splitting
open scoped unitInterval
variable {A B D : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]

def pre {p : C(A,D)} (s : Fibrewise.Splitting p) (e : B ≃ₜ A) :
    Fibrewise.Splitting (p.comp e.toContinuousMap) where
  sectionMap := e.symm.toContinuousMap.comp s.sectionMap
  right y := by
    change p (e (e.symm _)) = _
    rw [e.apply_symm_apply,s.right]
  move := ContinuousMap.curry ⟨fun x => e.symm (s.move (e x.1) x.2),by fun_prop⟩
  start x := congrArg e.symm (s.start (e x))
  finish x := (congrArg e.symm (s.finish _)).trans (e.symm_apply_apply _)
  over x t := by
    change p (e (e.symm (s.move (e x) t))) = _
    rw [e.apply_symm_apply,s.over]
    rfl
  fixed y t := by
    change e.symm (s.move (e (e.symm (s.sectionMap y))) t) = _
    rw [e.apply_symm_apply,s.fixed]
    rfl

end Fibrewise.Splitting

namespace Boundary
variable {n : ℕ} {N : SetPre (theta n)} {T : Pre (theta (n+1))}
variable (a : Transform N.const (T.pull (Reduction.top n).i)) (p : TopPair N)

theorem reduce_boundary (h : (topRim n).ZeroFibres T) :
    Fibrewise.Universal (project a p) :=
  let s := (deformation (h (TopPair.labelled p a))).pre
    (compare (topRim n) T (TopPair.labelled p a)).symm
  (s.post (identify a p) (q := project a p) (fun x => (project_eq a p x).symm)).universal

theorem classes_contractible (h : (topRim n).ZeroFibres T) (x : region a p) :
    ContractibleSpace (pathComponent x) := by
  have e : pathComponent x = project a p ⁻¹' {project a p x} := by
    ext y
    rw [mem_pathComponent_iff,← same_cell]
    exact eq_comm
  rw [e]
  exact (reduce_boundary a p h).fibres _

end Boundary

end
end WeakUnits.Geometry
