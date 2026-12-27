module
public import Geometry.QuasiUniversalProperty
public import Mathlib.CategoryTheory.Functor.Currying

@[expose] public section

/-! # A natural transformation gives a directed simplex of diagrams with its prescribed components -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {T K : SSet.{1}}
open Rezk.Kan hiding pre post
open Joyal.Marked (Inverts ExtensionTest IsLocalization inverting)
open SimplicialHo (Inverses Categorical Pair diagrams Related)

open Joyal.Prism (atPoint endAt Good)

section
variable {A B : Type 1} [Category.{0} A] [Category.{0} B] {F G : A ⥤ B}
open CategoryTheory (nerve nerveMap ComposableArrows)

def cylinderMap (t : F ⟶ G) : Δ[1] ⊗ nerve A ⟶ nerve B where
  app _ := ↾fun s => ((SimplexCategory.toCat.map
    (SSet.stdSimplex.objEquiv s.1)).toFunctor.prod' s.2) ⋙ Functor.uncurry.obj
      (ComposableArrows.mk₁ t)
  naturality _ _ _ := rfl

theorem cylinder_start (t : F ⟶ G) : endAt _ 0 ≫ cylinderMap t = nerveMap F := by
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro s
  refine Functor.hext (fun _ => rfl) ?_
  intro i j f
  exact heq_of_eq (Category.id_comp (F.map (s.map f)))

theorem cylinder_end (t : F ⟶ G) : endAt _ 1 ≫ cylinderMap t = nerveMap G := by
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro s
  refine Functor.hext (fun _ => rfl) ?_
  intro i j f
  exact heq_of_eq (Category.id_comp (G.map (s.map f)))

theorem cylinder_arrow (t : F ⟶ G) (x : A) :
    atPoint (cylinderMap t) (CategoryTheory.nerveEquiv.symm x) =
      ComposableArrows.mk₁ (t.app x) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change t.app x ≫ G.map (𝟙 x) = 𝟙 _ ≫ t.app x ≫ 𝟙 _
  rw [G.map_id,Category.id_comp]

end

end
end WeakUnits.Geometry.Localization
