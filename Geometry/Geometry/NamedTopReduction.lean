module
public import Geometry.NamedQuotients
public import Geometry.TopCellReduction

@[expose] public section

/-! # A stationary reduction with all the original four-cells as its centres -/

namespace WeakUnits.Geometry.NamedLabels
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta (Pre theta Transform)
open Theta.Positive.Rect (product)
open Tamsamani.Named (Stage Vertex cell classify)
open Tamsamani.Recursive.Essential (Obj Classes cl cl_eq clMap)
open ComponentsOfSpace (homeomorphism at_vertex)
variable {n : ℕ} {P Q : Pre (theta n)} {X Y : Tamsamani.Space.{0} n}

open Theta.Positive.Rect.Multi (Top)
open DiscreteBoundary (project on_theta cells labelled)
open Cells (StrictMap)
variable {K : Pre (theta 0)} {A : Tamsamani.Space.{0} 0} {D : Type}

def Fixed (K : Pre (theta 0)) (A : Tamsamani.Space.{0} 0)
    (v : D → Vertex K) (u : D → Obj A) :=
  Function.Bijective u ∧
  ∃ f : C(space (K.obj ()), cells A), Fibrewise.Universal f ∧
    (∀ i, f (vertex _ (v i)) = u i) ∧
    ∃ s : Fibrewise.Splitting f, ∀ i, s.sectionMap (u i) = vertex _ (v i)

theorem fixed (p : Stage K A) (k : Top K) (v : D → Vertex K)
    (h : StrictMap.OnFibre v Eq (Pasting.ConnectedBy (K.obj ()))) :
    Fixed K A v (fun i => cell p (v i)) := by
  let e := on_theta p.rect p.link
  let a : D ≃ Obj A := Equiv.ofBijective _ (Tamsamani.Named.last p v h)
  have eq (i : D) : project e (vertex _ (v i)) = a i :=
    labelled p.rect p.link (v i)
  have r := DiscreteBoundary.full_reduction e k
  obtain ⟨s,w⟩ := r.2 (v ∘ a.symm)
    (fun i => (eq (a.symm i)).trans (a.apply_symm_apply i))
  exact ⟨a.bijective,project e,r.1,eq,s,fun i =>
    (w (a i)).trans (congrArg (fun t => vertex _ (v t)) (a.symm_apply_apply i))⟩

open Cells
variable {B : Type} {d : ℕ} {S : Signature B d} {L : Layer S}
open Tamsamani.Named (step)

theorem pass {P : B → Pre (theta (n+1))} {X : B → Tamsamani.Space.{0} (n+1)}
    (p : ∀ b, Stage (P b) (X b)) (v : Theta.Direct.Names L P) (k : ∀ b, Top (P b))
    (b : L.Ends) : Top (Theta.Direct.rooms (n := n) v b) :=
  (k b.wall).homs (p b.wall).rect.complete _ _

end
end WeakUnits.Geometry.NamedLabels
