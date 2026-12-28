module
public import Geometry.CoherentInverses
public import Geometry.IntervalExtension
public import Geometry.NamedIntervals

@[expose] public section

/-! # Moving a specified vertex along an equivalence by an endofunctor equivalent to the identity -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {x y : X _⦋0⦌}
open SSet.HomotopyCategory (homMk)
open MonoidalCategory MonoidalClosed
open SimplicialHo (diagrams Categorical)

open SimplicialHo (pointIn bit arc interval atBit Related Inverses)

theorem move_vertex [X.Quasicategory] (e : X.Edge x y) (h : IsIso (homMk e)) :
    ∃ F : X ⟶ X, F.app _ x = y ∧ Related (𝟙 X) F ∧ Categorical F := by
  obtain ⟨f,r⟩ := extend e h
  have l : f.app _ (bit 0) = x :=
    ((arc 0 1).map f).src_eq.symm.trans
      ((congrArg (X.δ 1) r).trans e.src_eq)
  have t : f.app _ (bit 1) = y :=
    ((arc 0 1).map f).tgt_eq.symm.trans
      ((congrArg (X.δ 0) r).trans e.tgt_eq)
  let a : interval ⊗ 𝟙_ SSet.{u} ⟶ X := (ρ_ interval).hom ≫ f
  have m : Mono (pointIn (K := X) x) := by
    constructor
    intro K p q _
    apply SSet.hom_ext
    intro j
    apply ConcreteCategory.hom_ext
    intro z
    exact Subsingleton.elim (α := PUnit) _ _
  have w : atBit _ 0 ≫ a = pointIn x ≫ 𝟙 X := by
    apply (SSet.unitHomEquiv X).injective
    rw [Category.comp_id,pointIn,Equiv.apply_symm_apply]
    exact l
  obtain ⟨H,h₀,h₁⟩ := interval_start (pointIn (K := X) x) a (𝟙 X) w
  let F := atBit X 1 ≫ H
  have b : Related (𝟙 X) F := ⟨H,h₀,rfl⟩
  refine ⟨F,?_,b,Inverses.categorical (s := 𝟙 X) ⟨by rw [Category.comp_id]; exact b,
    by rw [Category.id_comp]; exact b⟩⟩
  have q : pointIn x ≫ F = atBit _ 1 ≫ a := by
    rw [← h₁]
    rfl
  rw [← SimplicialHo.evaluate_point,q]
  exact t

end
end WeakUnits.Geometry.Joyal
