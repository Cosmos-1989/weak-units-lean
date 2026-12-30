module
public import Geometry.PackedEdge

@[expose] public section

/-! # An explicit classifying equivalence on arrows of constant diagrams -/
namespace WeakUnits.Geometry.Rectangular.Parameters
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open SimplicialHo (diagrams named pointIn)
open Joyal (vertices point_name)
variable {K X Y P Q : SSet.{1}} {m : ℕ} {x : Vertices X m} {y : Vertices Y m}
open Joyal.Flow (Represents)
open Joyal (directed)
open SSet.HomotopyCategory (mk homMk)
variable {a b : X _⦋0⦌}
abbrev name (K : SSet.{1}) (a : X _⦋0⦌) :=
  named (SSet.const (X := K) (Y := X) a)

variable [X.Quasicategory]

/-- Component classes in the internal hom classify arrows of constant
diagrams in the homotopy category of the diagram quasicategory. -/
def classify (K : SSet.{1}) (a b : X _⦋0⦌) :
    π₀ (diagrams K (MappingSpace X a b)) ≃
      (name (X := X) K a ⟶ name (X := X) K b) := by
  letI := SimplicialHo.diagrams_quasi K X
  exact (Equiv.ofBijective _ (components_iso (pack_iso (X := X) K a b))).symm.trans
    (edgeClasses (X := diagrams K X) _ _)

theorem classify_pack (z : (fixed (X := X) K a b) _⦋0⦌) :
    classify (X := X) K a b
      (π₀.mk ((pack (X := X) K a b).app _ z)) = homMk (edgeAt z) := by
  have := SimplicialHo.diagrams_quasi K X
  let e := Equiv.ofBijective _ (components_iso (pack_iso (X := X) K a b))
  change ((e.symm.trans (edgeClasses (X := diagrams K X) _ _)) (e (π₀.mk z))) = _
  rw [Equiv.trans_apply,Equiv.symm_apply_apply,edgeClasses_mk]

theorem classified_by (u : K ⟶ MappingSpace X a b) :
    Represents (classify (X := X) K a b (component u)) (directed (strand u)) := by
  have := pack_iso (X := X) K a b
  let z := vertices K _ u
  obtain ⟨t,h⟩ := ((CategoryTheory.isIso_iff_bijective
    ((pack (X := X) K a b).app (op ⦋0⦌))).mp (by infer_instance)).2 z
  refine ⟨edgeAt t,packed_edge _ u h,?_⟩
  exact (classify_pack t).symm.trans
    (congrArg (fun t => classify (X := X) K a b (π₀.mk t)) h)

end
end WeakUnits.Geometry.Rectangular.Parameters
