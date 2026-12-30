module
public import Geometry.CellClassHomeomorphism

@[expose] public section

/-! # The class bijections act by the prescribed strict maps on all named representatives -/
namespace WeakUnits.Geometry.RecognitionTest
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive ComponentsOfSpace
open Cells Cells.Native Cells.Native.Recognition
open Tower.Coord (name read equivalent head)
open Outer (CompleteSegal)
open Rect.Multi (Top)
noncomputable section
variable {B D : Type} {n d w : ℕ} {S : Signature B d w} {T : Signature D d w}
    {f : FaceMap S T} {U : Tower w S n} {V : Tower w T n} {p : Tower.Strict f U V}
    {Y : B → Pre (theta n)} {Z : D → Pre (theta n)} {q : Recognition.Family U Y}
    {r : Recognition.Family V Z}

namespace LabelMap

def onPathSpaces : Test := fun {X Y} _ _ f =>
  ∃ e : ZerothHomotopy X ≃ₜ ZerothHomotopy Y, ∀ x, e x = Based.components f x

variable (g : LabelSquare p q r) (k : ∀ i, CompleteSegal (Y i)) (m : ∀ j, CompleteSegal (Z j))
    (t : ∀ i, Top (Y i)) (u : ∀ j, Top (Z j)) (a : Covers U q) (b : Covers V r)

theorem classes_of_equivalence {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (d : C(X,Y)) (h : equivalence d) : onPathSpaces d := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨Based.componentIso z,fun _ => rfl⟩

include k m t u a b

theorem classes_iff : p.exactCells ↔ AllMaps onPathSpaces g := by
  have h := (Recognition.realization k t a).1
  have j := (Recognition.realization m u b).1
  refine ⟨fun z => implies g classes_of_equivalence
    (to_equivalences g k m t u a b (Tower.Strict.dk_of_exact z)),?_⟩
  intro z
  apply Tower.Strict.exact_of_dk h j
  apply (iff_components g k m t u a b).mpr
  refine implies (P := onPathSpaces) g ?_ z
  rintro X Y _ _ f ⟨e,d⟩
  change Function.Bijective (Based.components f)
  rw [← funext d]
  exact e.bijective

theorem at_representatives (v : p.exactCells) (i : B) :
    ∃ e : classSpace U i ≃ₜ classSpace V (f.map i),
      (∀ x, e (Quot.mk _ x) = Quot.mk _ ((head p).val i x)) ∧
      ∀ z, classesHomeo (classifies_cells r m u b _) (e z) =
        Based.components (atPoint g i) (classesHomeo (classifies_cells q k t a i) z) := by
  obtain ⟨d,l⟩ := root g ((classes_iff g k m t u a b).mp v) i
  let H := classesHomeo (classifies_cells q k t a i)
  let K := classesHomeo (classifies_cells r m u b (f.map i))
  let E := (H.trans d).trans K.symm
  have e (z : classSpace U i) : K (E z) = Based.components (atPoint g i) (H z) :=
    (K.apply_symm_apply (d (H z))).trans (l (H z))
  refine ⟨E,fun x => K.injective ?_,e⟩
  exact (e _).trans (classesHomeo_map g i (classifies_cells q k t a i)
    (classifies_cells r m u b (f.map i)) (Quot.mk _ x))

end LabelMap

end
end WeakUnits.Geometry.RecognitionTest
