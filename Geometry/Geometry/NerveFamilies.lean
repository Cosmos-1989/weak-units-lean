module
public import Geometry.CurriedVertices
public import Geometry.MarkedNerveTransformations

@[expose] public section

/-! # Evaluation of diagrams of bifunctors as one simplicial family -/
namespace WeakUnits.Geometry.Joyal.Nerves
open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial
open Joyal.Marked
open SimplicialHo (Related diagrams)
noncomputable section
variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    {W : MorphismProperty C} {V : MorphismProperty D} {U : MorphismProperty E}
    {A B T : SSet.{1}} {i : nerve C ⟶ A} {j : nerve D ⟶ B}
open MonoidalClosed SimplicialHo
open Joyal.Marked (sliceAt)
open CategoryTheory.ComposableArrows (mk₀ mk₁)
variable {I : Type 1} [Category.{1} I] (H : I ⥤ C × D ⥤ E)
def total : nerve I ⊗ (nerve C ⊗ nerve D) ⟶ nerve E where
  app _ := ↾fun e => e.1.prod' (e.2.1.prod' e.2.2) ⋙ Functor.uncurry.obj H
  naturality _ _ _ := rfl

theorem at_object (x : I) :
    sliceAt (X := nerve I) (mk₀ x) (nerve C ⊗ nerve D) ≫ total H =
      Nerves.evaluate (H.obj x) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨a,b⟩
  refine Functor.hext (fun _ => rfl) ?_
  intro i j f
  apply heq_of_eq
  change (H.map (𝟙 x)).app (a.obj i,b.obj i) ≫ (H.obj x).map (Y := (a.obj j,b.obj j)) (a.map f,b.map f) = _
  rw [H.map_id,NatTrans.id_app,Category.id_comp]
  rfl

theorem at_arrow {x y : I} (p : x ⟶ y) (c : C) (d : D) :
    (total H).app (op ⦋1⦌) (mk₁ p,(nerve C ⊗ nerve D).σ 0 (mk₀ c,mk₀ d)) =
      mk₁ ((H.map p).app (c,d)) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (H.map p).app (c,d) ≫ (H.obj y).map (𝟙 (c,d)) =
    𝟙 _ ≫ (H.map p).app (c,d) ≫ 𝟙 _
  rw [(H.obj y).map_id,Category.id_comp]

def family (l : nerve E ⟶ T) := transpose (total H ≫ l)

theorem family_vertex (l : nerve E ⟶ T) (x : I) :
    (family H l).app (op ⦋0⦌) (mk₀ x) = vertices _ _ (Nerves.evaluate (H.obj x) ≫ l) := by
  refine (transpose_vertex (total H ≫ l) (mk₀ x)).trans ?_
  rw [← Category.assoc,at_object]

end
end WeakUnits.Geometry.Joyal.Nerves
