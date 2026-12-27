module
public import Geometry.CoherentRestriction

@[expose] public section

/-! # Maps as vertices and their restrictions, evaluations and endpoints -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open MonoidalCategory MonoidalClosed
variable {P : X _⦋0⦌ → Prop}

open SimplicialHo

open SSet.HomotopyCategory (homMk)
open Joyal.Prism (atPoint endAt Good)

def vertices (Y X : SSet.{u}) : (Y ⟶ X) ≃ (diagrams Y X) _⦋0⦌ :=
  curryHomEquiv'.trans (SSet.unitHomEquiv _)

theorem vertices_pre (i : Z ⟶ Y) (g : Y ⟶ X) :
    ((pre i).app X).app _ (vertices Y X g) = vertices Z X (i ≫ g) :=
  congrArg SSet.HomotopyCategory.objEquiv (named_pre i g)

theorem vertices_post (g : Y ⟶ X) (i : X ⟶ Z) :
    ((ihom Y).map i).app _ (vertices Y X g) = vertices Y Z (g ≫ i) :=
  congrArg SSet.HomotopyCategory.objEquiv (named_post g i)

theorem vertices_evaluate (y : Y _⦋0⦌) (g : Y ⟶ X) :
    (evaluate X y).app _ (vertices Y X g) = g.app _ y := by
  have h : (pointIn y).app _ PUnit.unit = y := (SSet.unitHomEquiv Y).apply_symm_apply y
  have c : uncurry (curry' g) = (ρ_ Y).hom ≫ g := uncurry_curry _
  let yz : (Y ⊗ 𝟙_ SSet) _⦋0⦌ := (y,PUnit.unit)
  rw [uncurry_eq] at c
  have d := ConcreteCategory.congr_hom (NatTrans.congr_app c (op ⦋0⦌)) yz
  change ((ihom.ev Y).app X).app _ ((pointIn y).app _ PUnit.unit,vertices Y X g) = _
  rw [h]
  exact d

abbrev directed (f : Δ[1] ⊗ Y ⟶ X) := SSet.yonedaEquiv (transpose f)

theorem directed_end (f : Δ[1] ⊗ Y ⟶ X) (j : Fin 2) :
    (diagrams Y X).δ j.rev (directed f) = vertices Y X (endAt _ j ≫ f) := by
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := Large.encode (Prism.stamp j 0)
  have a : pointIn z ≫ transpose f = curry' (endAt Y j ≫ f) := by
    unfold transpose curry'
    rw [← curry_natural_left,← Category.assoc,← Category.assoc]
    rfl
  have b := SSet.δ_naturality_apply (transpose f) j.rev (SSet.yonedaEquiv (𝟙 Δ[1]))
  have l : (Δ[1] : SSet.{u}).δ j.rev (SSet.yonedaEquiv (𝟙 Δ[1])) = z := by
    apply SSet.stdSimplex.objEquiv.injective
    ext r
    fin_cases r
    fin_cases j <;> rfl
  rw [l] at b
  exact b.symm.trans ((evaluate_point z (transpose f)).symm.trans (congrArg (SSet.unitHomEquiv _) a))

theorem directed_restrict (f : Δ[1] ⊗ Y ⟶ X) (i : Z ⟶ Y) :
    ((pre i).app X).app _ (directed f) = directed (Δ[1] ◁ i ≫ f) := by
  rw [directed,directed,transpose_restrict]
  rfl

def directedEquiv (Y X : SSet.{u}) : (Δ[1] ⊗ Y ⟶ X) ≃ (diagrams Y X) _⦋1⦌ where
  toFun := directed
  invFun e := untranspose (SSet.yonedaEquiv.symm e)
  left_inv f := (congrArg untranspose (SSet.yonedaEquiv.symm_apply_apply (transpose f))).trans
    (untranspose_back f)
  right_inv e := by rw [directed,transpose_back,SSet.yonedaEquiv.apply_symm_apply]

end
end WeakUnits.Geometry.Joyal
