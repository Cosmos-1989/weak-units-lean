module
public import Geometry.NaturalPrismEquivalence

@[expose] public section

/-! # The simplicial set of natural homotopies with prescribed restriction -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}
namespace Families
open Theta.Indexed.Parameters
variable {W : Wide I} {M N : Source (Index J) (Augmented.cat W)}
    {T U : J ⥤ PositiveDiagram W} {K L : SSet.{0}}
open SSet MonoidalCategory Joyal.Prism
variable {X Y : Pasting.Simp} {n : ℕ}
variable {A B : J ⥤ PositiveDiagram W} {v : A ⟶ B}
    {b : Fin 2 → (B ⟶ T)} {w : tensorDiagram A Δ[1] ⟶ T}

def restrictPrism {m n : ℕ} (d : ⦋m⦌ ⟶ ⦋n⦌) (q : NaturalPrisms v b w n) :
    NaturalPrisms v b w m := by
  let f := SSet.stdSimplex.map d
  let t := Δ[1] ◁ f
  refine ⟨external (𝟙 B) t ≫ q.val,?_,?_⟩
  · intro i
    have e : external (𝟙 B) (endAt Δ[m] i) ≫ external (𝟙 B) t =
        external (𝟙 B) f ≫ external (𝟙 B) (endAt Δ[n] i) := rfl
    rw [← Category.assoc,e,Category.assoc,q.property.1 i]
    rfl
  have e : external v (𝟙 _) ≫ external (𝟙 B) t =
      external (𝟙 A) t ≫ external v (𝟙 _) := rfl
  rw [← Category.assoc,e,Category.assoc,q.property.2]
  rfl

def extensionSpace (v : A ⟶ B) (b : Fin 2 → (B ⟶ T)) (w : tensorDiagram A Δ[1] ⟶ T) :
    SSet.{0} where
  obj a := NaturalPrisms v b w a.unop.len
  map d := ↾(restrictPrism d.unop)
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro q
    apply Subtype.ext
    change external (𝟙 B) (Δ[1] ◁ SSet.stdSimplex.map (𝟙 ⦋a.unop.len⦌)) ≫ q.val = q.val
    rw [CategoryTheory.Functor.map_id,MonoidalCategory.whiskerLeft_id]
    exact Category.id_comp _
  map_comp d e := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl

end Families
end
end WeakUnits.Geometry.Sites.Diagrams
