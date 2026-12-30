module
public import Geometry.PlainHomotopyExtension

@[expose] public section

/-! # Changing the source of a path family and its space of extensions -/
namespace WeakUnits.Geometry.Sites.Prescribed
open CategoryTheory Opposite
open scoped Simplicial
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue Fills)
open Diagrams.Families renaming tensorMap → paramMap
open Theta Theta.Site Theta.Positive
noncomputable section
variable {C : Theta.Cat} {W : Wide C}
    {D E B A T : PositiveDiagram W} {K L : SSet.{0}}
    {v : D ⟶ E} {w : D ⟶ B} {e : Fin 2 → (E ⟶ T)} {b : Fin 2 → (B ⟶ T)}
    {g : tensorValue D Δ[1] ⟶ T}
def Paths.pull (f : E ⟶ B) (k : ∀ j, f ≫ b j = e j) (p : Paths b K) :
    Paths e K := by
  refine ⟨paramMap f (𝟙 _) ≫ p.val,fun j => ?_⟩
  have d : paramMap (𝟙 E) (endAt K j) ≫ paramMap f (𝟙 _) =
      paramMap f (𝟙 K) ≫ paramMap (𝟙 B) (endAt K j) := rfl
  rw [← Category.assoc,d,Category.assoc,p.property,← k j]
  rfl

def Prism.pull (f : E ⟶ B) (i : v ≫ f = w) (k : ∀ j, f ≫ b j = e j)
    {n : ℕ} (p : Prism w b g n) : Prism v e g n := by
  refine ⟨(Paths.pull f k (K := Δ[n]) ⟨p.val,p.property.1⟩).val,
    (Paths.pull f k (K := Δ[n]) ⟨p.val,p.property.1⟩).property,?_⟩
  have r : paramMap v (𝟙 (Δ[1] ⊗ Δ[n])) ≫ paramMap f (𝟙 _) =
      paramMap (v ≫ f) (𝟙 (Δ[1] ⊗ Δ[n])) := rfl
  change paramMap v (𝟙 _) ≫ paramMap f (𝟙 _) ≫ p.val = _
  rw [← Category.assoc,r,i,p.property.2]

def pull (f : E ⟶ B) (i : v ≫ f = w) (k : ∀ j, f ≫ b j = e j) :
    solutions w b g ⟶ solutions v e g where
  app _ := ↾(Prism.pull f i k)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl

theorem undo {f : E ⟶ B} {r : B ⟶ E} (a : f ≫ r = 𝟙 E)
    {K : SSet.{0}} (t : tensorValue E K ⟶ T) :
    paramMap f (𝟙 _) ≫ paramMap r (𝟙 _) ≫ t = t := by
  have l : paramMap f (𝟙 K) ≫ paramMap r (𝟙 _) = paramMap (f ≫ r) (𝟙 K) := rfl
  rw [← Category.assoc,l,a]
  exact Category.id_comp _

end
end WeakUnits.Geometry.Sites.Prescribed
