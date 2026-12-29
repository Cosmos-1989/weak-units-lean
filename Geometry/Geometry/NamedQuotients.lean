module
public import Geometry.DiscreteObjectClasses
public import Geometry.CellComponentQuotient

@[expose] public section

/-! # Realized classes computed from the original strict labels -/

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

open RecognitionTest (Classifies)
open Cells (StrictMap)
variable {D : Type} {R : D → D → Prop}

def point (P : Pre (theta n)) (v : D → Vertex P) (i : D) :=
  ZerothHomotopy.mk (vertex _ (v i))

def Exact (R : D → D → Prop) (P : Pre (theta n)) (X : Tamsamani.Space.{0} n)
    (v : D → Vertex P) (u : D → Obj X) :=
  Classifies R (point P v) ∧ Classifies R (fun i => cl X (u i)) ∧
    ∃ e : ZerothHomotopy (space (P.obj (theta n).pt)) ≃ₜ classes X,
      ∀ i, e (point P v i) = cl X (u i)

theorem classifies (p : Stage P X) (v : D → Vertex P)
    (h : StrictMap.OnFibre v R (Pasting.ConnectedBy (P.obj (theta n).pt))) :
    Exact R P X v (fun i => cell p (v i)) := by
  have w := Tamsamani.Named.identifies p v h
  have a : Classifies R (fun i => cl X (cell p (v i))) := by
    refine ⟨?_,fun x y => (w.detects x y).trans cl_eq.symm⟩
    intro y
    obtain ⟨y⟩ := y
    obtain ⟨x,r⟩ := w.onto y
    exact ⟨x,cl_eq.mpr r⟩
  refine ⟨⟨?_,?_⟩,a,classifySpace p,fun i => value p (v i)⟩
  · intro y
    obtain ⟨i,r⟩ := a.onto (classifySpace p y)
    exact ⟨i,(classifySpace p).injective ((value p (v i)).trans r)⟩
  intro i j
  exact (a.detects i j).trans (by
    rw [← value p (v i),← value p (v j)]
    exact (classifySpace p).injective.eq_iff)

open Tamsamani.Named (mark)
open Cells
variable {B : Type} {d : ℕ} {S : Signature B d} {A : Layer S}

theorem layer {P : B → Pre (theta n)} {X : B → Tamsamani.Space.{0} n}
    (p : ∀ b, Stage (P b) (X b)) {v : Theta.Direct.Names A P} {R : Parallel A}
    (h : Theta.Direct.Reads R v) (b : B) :
    Exact (R b) (P b) (X b) (v b) (mark p v b) :=
  classifies (p b) _ (h b)

end
end WeakUnits.Geometry.NamedLabels
