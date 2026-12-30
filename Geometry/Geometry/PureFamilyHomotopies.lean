module
public import Geometry.PureFamilyRepresentatives
public import Geometry.DiagramEndpointTimes

@[expose] public section

/-! # Evaluation at the two ends of the diagram cylinder after localization -/
namespace WeakUnits.Geometry.Sites.PureAmbient.Families
open CategoryTheory Opposite Categories
open scoped Simplicial
open Theta Positive
open Ordinary (Relative RelFun)
noncomputable section
variable {I : Theta.Cat} {W : Wide I} {J : Type} [Category.{0} J]
    {A B Z : J ⥤ PositiveDiagram W}
open Diagrams.Families (tensorDiagram forgetParam insertTime)

theorem parameter_weak (A : J ⥤ PositiveDiagram W) :
    (family J W).weak (forgetParam A Δ[1]) := by
  intro x t
  apply (Small.weak_iff _).mpr
  apply Pasting.KanTest.of_equiv
  refine ⟨extract (((insertTime A 0).app x).app t),.step ?_,.refl _⟩
  refine { run := fun s u => (s.1,Small.encode (Pasting.Lifting.shrink (Small.decode s.2) u))
           natural := fun _ _ _ => rfl
           start := fun _ => rfl
           finish := fun s => Prod.ext rfl ?_ }
  exact Small.encode_decode s.2

theorem agree_after {D : Type*} [Category* D] (F : Base (family J W) ⥤ D)
    (w : (weak (family J W)).IsInvertedBy F)
    (p : Fin 2 → (A ⟶ Z)) (H : tensorDiagram A Δ[1] ⟶ Z)
    (h : ∀ l, insertTime A l ≫ H = p l) :
    F.map (X := atObj A) (Y := atObj Z) (p 0) =
      F.map (X := atObj A) (Y := atObj Z) (p 1) := by
  let I (l : Fin 2) : atObj A ⟶ atObj (tensorDiagram A Δ[1]) := insertTime A l
  let q : atObj (tensorDiagram A Δ[1]) ⟶ atObj A := forgetParam A Δ[1]
  have : IsIso (F.map q) := w q (parameter_weak A)
  have a (l : Fin 2) : F.map (I l) ≫ F.map q = 𝟙 _ := by
    rw [← F.map_comp,show I l ≫ q = 𝟙 _ from rfl,F.map_id]
  have r : F.map (I 0) = F.map (I 1) := (cancel_mono (F.map q)).mp ((a 0).trans (a 1).symm)
  let k : atObj (tensorDiagram A Δ[1]) ⟶ atObj Z := H
  rw [← h 0,← h 1]
  change F.map (I 0 ≫ k) = F.map (I 1 ≫ k)
  rw [F.map_comp,F.map_comp,r]

end
end WeakUnits.Geometry.Sites.PureAmbient.Families
