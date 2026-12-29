module
public import Geometry.SupplementedPresentation

@[expose] public section

/-! # Chosen extensions as natural sections of restriction on Hom functors -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive
namespace PrescribedFillers
variable {I : Theta.Cat} {A B T : Full I} {J : Type} (P : Presented I)
    (D : J → SmallObject.Test I)
    (w : ∀ j, P.tested (transform (D j).inc))

variable (j : J)

def fill (w : ∀ j, P.tested (transform (D j).inc)) (j : J)
    (u : simplicial (D j).src ⟶ (resolve P D w).obj A) :
    simplicial (D j).dst ⟶ (resolve P D w).obj A :=
  maps (simplicial (D j).dst) _ (Entire.Fill.choose (enlargedTests P D)
    (X := read A) (.inr j) (readMap u))

theorem restriction (u : simplicial (D j).src ⟶ (resolve P D w).obj A) :
    transform (D j).inc ≫ fill P D w j u = u :=
  read_injective (Entire.Fill.restrict_choice (enlargedTests P D)
    (X := read A) (.inr j) (readMap u))

theorem preserved (a : A ⟶ B)
    (u : simplicial (D j).src ⟶ (resolve P D w).obj A) :
    fill P D w j u ≫ (resolve P D w).map a =
      fill P D w j (u ≫ (resolve P D w).map a) :=
  read_injective (Entire.Fill.preserved (enlargedTests P D)
    (readMap a) (.inr j) (readMap u))

def sectionMap (w : ∀ j, P.tested (transform (D j).inc)) (j : J) :
    resolve P D w ⋙ coyoneda.obj (op (simplicial (D j).src)) ⟶
      resolve P D w ⋙ coyoneda.obj (op (simplicial (D j).dst)) where
  app _ := ↾(fill P D w j)
  naturality _ _ a := ConcreteCategory.hom_ext _ _
    (fun u => (preserved P D w j a u).symm)

theorem split :
    sectionMap P D w j ≫ Functor.whiskerLeft (resolve P D w)
      (coyoneda.map (transform (D j).inc).op) = 𝟙 _ := by
  ext A u
  exact restriction P D w j u

end PrescribedFillers
end
end WeakUnits.Geometry.Sites
