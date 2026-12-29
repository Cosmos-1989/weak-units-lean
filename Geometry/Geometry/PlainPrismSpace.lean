module
public import Geometry.MovingPathExtension

@[expose] public section

/-! # The extension space built directly from transformations on simplicial prisms -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Prescribed
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue)
open Diagrams.Families renaming tensorMap → paramMap
open Theta.Indexed.Parameters
variable {C : Theta.Cat} {W : Wide C}
    {K L : SSet.{0}} {U V : Pasting.Simp}

variable {D E T : PositiveDiagram W} {v : D ⟶ E} {e : Fin 2 → (E ⟶ T)}
    {g : tensorValue D Δ[1] ⟶ T}

def Prism (v : D ⟶ E) (e : Fin 2 → (E ⟶ T)) (g : tensorValue D Δ[1] ⟶ T) (n : ℕ) :=
  {u : tensorValue E (Δ[1] ⊗ Δ[n]) ⟶ T //
    (∀ j, paramMap (𝟙 E) (endAt Δ[n] j) ≫ u = proj E Δ[n] ≫ e j) ∧
      paramMap v (𝟙 _) ≫ u = paramMap (𝟙 D) (CartesianMonoidalCategory.fst Δ[1] Δ[n]) ≫ g}

def restrictPrism {m n : ℕ} (d : ⦋m⦌ ⟶ ⦋n⦌) (q : Prism v e g n) :
    Prism v e g m := by
  let f := SSet.stdSimplex.map d
  let t := Δ[1] ◁ f
  refine ⟨paramMap (𝟙 E) t ≫ q.val,?_,?_⟩
  · intro i
    have a : paramMap (𝟙 E) (endAt Δ[m] i) ≫ paramMap (𝟙 E) t =
        paramMap (𝟙 E) f ≫ paramMap (𝟙 E) (endAt Δ[n] i) := rfl
    rw [← Category.assoc,a,Category.assoc,q.property.1 i]
    rfl
  have a : paramMap v (𝟙 _) ≫ paramMap (𝟙 E) t =
      paramMap (𝟙 D) t ≫ paramMap v (𝟙 _) := rfl
  rw [← Category.assoc,a,Category.assoc,q.property.2]
  rfl

def solutions (v : D ⟶ E) (e : Fin 2 → (E ⟶ T)) (g : tensorValue D Δ[1] ⟶ T) :
    SSet.{0} where
  obj a := Prism v e g a.unop.len
  map d := ↾(restrictPrism d.unop)
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro q
    apply Subtype.ext
    change paramMap (𝟙 E) (Δ[1] ◁ SSet.stdSimplex.map (𝟙 ⦋a.unop.len⦌)) ≫ q.val = q.val
    rw [CategoryTheory.Functor.map_id,MonoidalCategory.whiskerLeft_id]
    exact Category.id_comp _
  map_comp d e := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl

end Prescribed
end
end WeakUnits.Geometry.Sites
