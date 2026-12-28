module
public import Geometry.HomologyClass

@[expose] public section

/-! # Additivity and naturality of the comparison with simplicial homology -/

namespace WeakUnits.Geometry.IntegralChains
open CategoryTheory Limits
open scoped Simplicial
open Pasting Pasting.Integral
noncomputable section
universe u v
variable {A B : Type} {M : Type*} [AddCommGroup M]
    {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
    {X Y : Pasting.Simp} {m n : ℕ} (R : C)

variable [CategoryWithHomology C]
open HomologicalComplex

theorem ofClass_zero : ofClass R (0 : H₁ X) = 0 := by
  change cycleClass R (empty X) = 0
  rw [← cancel_mono ((complex R X).homologyι 1),cycleClass_ι]
  have e : chain R (empty X) = 0 := ev_zero _
  rw [e,zero_comp,zero_comp]

theorem ofClass_add (a b : H₁ X) :
    ofClass R (a + b) = ofClass R a + ofClass R b := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep a
  obtain ⟨b,rfl⟩ := Quotient.exists_rep b
  change cycleClass R (a.plus b) = cycleClass R a + cycleClass R b
  rw [← cancel_mono ((complex R X).homologyι 1),Preadditive.add_comp,
    cycleClass_ι,cycleClass_ι,cycleClass_ι]
  have e : chain R (a.plus b) = chain R a + chain R b := ev_add _ _ _
  rw [e,Preadditive.add_comp]

omit [CategoryWithHomology C] in
theorem chain_image (a : Cycle X) (f : Pasting.Map X Y) :
    chain R (a.image f) =
      chain R a ≫ (SSet.chainComplexMap (arrow f) R).f 1 := by
  unfold chain Cycle.image
  dsimp only
  rw [evaluate_map,evaluate_comp]
  apply congrArg (fun g => evaluate g a.chain)
  exact funext fun x => ((diagram X).ι_chainComplexMap_f (diagram Y) (arrow f) R (n := 1) x).symm

theorem natural (a : H₁ X) (f : Pasting.Map X Y) :
    ofClass R (push f a) = ofClass R a ≫ SSet.homologyMap (arrow f) R 1 := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep a
  change cycleClass R (a.image f) =
    cycleClass R a ≫ homologyMap (SSet.chainComplexMap (arrow f) R) 1
  rw [← cancel_mono ((complex R Y).homologyι 1),cycleClass_ι,Category.assoc,
    homologyι_naturality, ← Category.assoc,cycleClass_ι, Category.assoc,p_opcyclesMap,
    chain_image, Category.assoc]

end
end WeakUnits.Geometry.IntegralChains
