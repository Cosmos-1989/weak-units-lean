module
public import Geometry.TransportedModel
public import Geometry.ModelPresentations

@[expose] public section

/-! # Simplicial sets as diagrams on the terminal site -/
namespace WeakUnits.Geometry.SingleSite
open CategoryTheory Limits Opposite HomotopicalAlgebra
open Sites (Shape Full)
noncomputable section
variable {K L A B : SSet.{0}}

abbrev I := (Shape Theta.base)ᵒᵖ
abbrev star : I := op (show Shape Theta.base from ())
abbrev constant := Functor.const I (C := SSet.{0})
abbrev evaluate := (evaluation I SSet.{0}).obj star

theorem unique (i : I) : i = star := rfl
theorem unique_map {i j : I} (u : i ⟶ j) : u = 𝟙 star := by
  apply Quiver.Hom.unop_inj
  exact Subsingleton.elim (α := Unit) _ _

def components (F : Full Theta.base) : constant.obj (evaluate.obj F) ≅ F :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j u
    obtain rfl := unique i
    obtain rfl := unique j
    change 𝟙 (F.obj star) ≫ 𝟙 _ = 𝟙 _ ≫ F.map u
    rw [unique_map u, F.map_id])

def diagrams : SSet.{0} ≌ Full Theta.base where
  functor := constant
  inverse := evaluate
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    change f ≫ 𝟙 B = 𝟙 A ≫ f
    simp)
  counitIso := NatIso.ofComponents components (by
    intro F G f
    apply NatTrans.ext
    funext i
    change f.app star ≫ 𝟙 _ = 𝟙 _ ≫ f.app star
    simp)
  functor_unitIso_comp X := by
    apply NatTrans.ext
    funext i
    exact Category.id_comp _

end
end WeakUnits.Geometry.SingleSite
