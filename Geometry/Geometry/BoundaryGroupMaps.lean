module
public import Geometry.BoundaryMapEquivalences

@[expose] public section

/-! # The weak homotopy equivalence test on all named boundaries -/

namespace WeakUnits.Geometry.RecognitionTest
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive ComponentsOfSpace
open Cells Cells.Native Cells.Native.Recognition
open Tower.Coord (name read equivalent)
open Labels.Joint (individual)
open Outer (CompleteSegal)
open Rect.Multi (Top)
noncomputable section
variable {B : Type} {n d w : ℕ} {S : Signature B d w}
open Tower.Coord (head)
namespace LabelMap
variable {D : Type} {T : Signature D d w} {f : FaceMap S T}

open scoped Topology Topology.Homotopy

def weakHomotopy : Test := fun {X Y} _ _ f =>
  onComponents f ∧ ∀ (x : X) (n : ℕ),
    ∃ e : π_ (n+1) X x ≃* π_ (n+1) Y (f x),
      ∀ z : Ω^ (Fin (n+1)) X x, e ⟦z⟧ = ⟦Based.image f z⟧

theorem weak_of_equivalence {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (h : equivalence f) : weakHomotopy f := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨(Based.componentIso e).bijective,fun x n =>
    ⟨Based.groupIso (Fin (n+1)) e x,fun z => Based.groupIso_apply e z⟩⟩

variable {U : Tower w S n} {V : Tower w T n} {p : Tower.Strict f U V}
    {Y : B → Pre (theta n)} {Z : D → Pre (theta n)} {q : Recognition.Family U Y}
    {r : Recognition.Family V Z} (g : LabelSquare p q r)
    (k : ∀ i, CompleteSegal (Y i)) (m : ∀ j, CompleteSegal (Z j))
    (t : ∀ i, Top (Y i)) (u : ∀ j, Top (Z j)) (a : Covers U q) (b : Covers V r)

include k m t u a b

theorem iff_weakHomotopy : p.cellDK ↔ AllMaps weakHomotopy g :=
  ⟨fun h => implies g weak_of_equivalence (to_equivalences g k m t u a b h),
    fun h => (iff_components g k m t u a b).mpr
      (implies (P := weakHomotopy) g (fun _ c => c.1) h)⟩

/-- All maps and all basepoints refer to the given square. No
replacement of the strict source or of the chosen names is needed. -/
theorem joint : p.preservesCells ∧
    (p.cellDK ↔ (∀ i, Realization.Pointwise (g.app i))) ∧
    (p.cellDK ↔ AllMaps onComponents g) ∧
    (p.cellDK ↔ AllMaps weakHomotopy g) ∧ (p.cellDK ↔ AllMaps equivalence g) :=
  ⟨g.preserves_cells k m t u a b,g.detects k m t u a b,iff_components g k m t u a b,
    iff_weakHomotopy g k m t u a b,iff_equivalences g k m t u a b⟩

end LabelMap
end
end WeakUnits.Geometry.RecognitionTest
