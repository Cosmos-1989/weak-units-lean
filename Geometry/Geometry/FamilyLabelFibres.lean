module
public import Geometry.CylinderLabelFibres

@[expose] public section

/-! # Simultaneous realization of a covered family with all labels fixed -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.CellLabels
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open RecognitionTest (ExactCells exact_cells)
open Recognition (Covers)
noncomputable section
variable {B : Type} {n d w : ℕ} {S : Signature B d w}
variable (U : Tower w S n) {Y : B → Full (theta n)}
    (q : Recognition.Family U (fun a => read (Y a)))
    (k : ∀ a, Complete (Y a)) (t : ∀ a, Truncated (Y a))

theorem product_contractible {I : Type} (X : I → Type) [∀ i, TopologicalSpace (X i)]
    (c : ∀ i, ContractibleSpace (X i)) : ContractibleSpace (∀ i, X i) := by
  choose x h using fun i => @id_nullhomotopic (X i) _ (c i)
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨x,ContinuousMap.Homotopic.piMap h⟩

include k t in
theorem valid (h : Covers U q) (a : B) :
    ((U.marks a).valid (read (Y a))).has (q a).plain := by
  obtain ⟨_,f,e,_⟩ := lift_of_coverage U q k t h
  exact (FullCylinder.extension _ (k a) _).mp ⟨f a,congrFun e a⟩

abbrev liftSpace (h : Covers U q) (a : B) :=
  Geometry.realize (FullCylinder.project (U.marks a) (Y a)) ⁻¹'
    {vertex ((U.marks a).valid (read (Y a))).toSimp ⟨(q a).plain,valid U q k t h a⟩}

theorem lifts_contractible (h : Covers U q) :
    ContractibleSpace (∀ a : B, ↥(liftSpace U q k t h a)) :=
  product_contractible _ (fun a => FullCylinder.contractible _ (k a) _ (valid U q k t h a))

include k in
theorem unique {f g : ∀ a, completed (U.marks a) ⟶ Y a}
    (l : transported U f = q) (r : transported U g = q) :
    (∀ a, component (f a) = component (g a)) ∧
      ContractibleSpace (∀ a, Geometry.space (FullCylinder.paths (U.marks a) (f a) (g a))) := by
  have z (a : B) := FullCylinder.fixed_paths (U.marks a) (k a) (q a)
    (f := f a) (g := g a) (congrFun l a) (congrFun r a)
  exact ⟨fun a => (z a).1,product_contractible _ (fun a => (z a).2)⟩

end
end WeakUnits.Geometry.Sites.MarkedCompletion.CellLabels
