module
public import WeakUnits.DiscreteComparison
public import Geometry.RealizedComponents

@[expose] public section

/-! # Path components of each Θ hom and object classes in its Tamsamani hom -/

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

def classes (X : Tamsamani.Space.{0} n) : TopCat := @TopCat.of (Classes X) ⊥

instance (X : Tamsamani.Space.{0} n) : DiscreteTopology (classes X) := ⟨rfl⟩

variable (p : Stage P X)

theorem same (x y : Vertex P) :
    cl X (cell p x) = cl X (cell p y) ↔
      (P.obj (theta n).pt).cls x = (P.obj (theta n).pt).cls y :=
  cl_eq.trans (((classify p).detects x y).symm.trans Pasting.connectedBy_iff)

def assign : (P.obj (theta n).pt).components → Classes X :=
  Quotient.lift (fun x => cl X (cell p x)) (fun x y e =>
    (same p x y).mpr (Quotient.sound e))

theorem bijective : Function.Bijective (assign p) := by
  constructor
  · intro x y
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    exact (same p x y).mp
  intro y
  obtain ⟨y⟩ := y
  obtain ⟨x,h⟩ := (classify p).onto y
  exact ⟨(P.obj (theta n).pt).cls x,cl_eq.mpr h⟩

def classifySpace : ZerothHomotopy (space (P.obj (theta n).pt)) ≃ₜ classes X :=
  (homeomorphism _).trans
    (Equiv.toHomeomorphOfDiscrete (Equiv.ofBijective _ (bijective p)))

theorem value (x : Vertex P) :
    classifySpace p (.mk (vertex _ x)) = cl X (cell p x) :=
  congrArg (assign p) (at_vertex x)

theorem natural {p : Stage P X} {q : Stage Q Y} {f : Transform P Q} {g : Tamsamani.Hom X Y}
    (s : Tamsamani.Named.Map p q f g) (x : ZerothHomotopy (space (P.obj (theta n).pt))) :
    classifySpace q (Based.components (realize (f.val (theta n).pt)).hom x) =
      clMap g (classifySpace p x) := by
  refine (congrArg (assign q) (ComponentsOfSpace.natural _ x)).trans ?_
  change _ = clMap g (assign p (homeomorphism (P.obj (theta n).pt) x))
  generalize homeomorphism (P.obj (theta n).pt) x = z
  obtain ⟨z⟩ := z
  exact congrArg (cl Y) (s.on_cells z).symm

end
end WeakUnits.Geometry.NamedLabels
