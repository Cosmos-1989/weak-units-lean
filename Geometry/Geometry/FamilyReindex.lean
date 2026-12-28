module
public import Geometry.RealizedRows

@[expose] public section

/-! # Coproduct comparison along maps of dependent families -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Theta.Positive.Assembly
noncomputable section
variable {n : ℕ} {I J : Type} {C : Theta.Cat}

namespace Family
variable {K : Type} {F : I → PositiveDiagram n} {G : J → PositiveDiagram n}
  {H : K → PositiveDiagram n}
  (s : I → J) (f : ∀ i, F i ⟶ G (s i))

def move : union F ⟶ union G :=
  Coproduct.desc (tags F) (M := (union G).marking) fun i => f i ≫ inj G (s i)

theorem move_inj (i : I) :
    inj F i ≫ move s f = f i ≫ inj G (s i) :=
  Coproduct.injection_desc _ _ i

theorem union_ext {T : PositiveDiagram n} {u v : union F ⟶ T}
    (e : ∀ i, inj F i ≫ u = inj F i ≫ v) : u = v :=
  Coproduct.ext (tags F) (M := T.marking) (u := u) (v := v) e

def mapped : ∐ completedAt F ⟶ ∐ completedAt G :=
  Sigma.desc fun i => (realization n).map (f i) ≫ Sigma.ι (completedAt G) (s i)

theorem mapped_inj (i : I) :
    Sigma.ι (completedAt F) i ≫ mapped s f =
      (realization n).map (f i) ≫ Sigma.ι (completedAt G) (s i) :=
  Sigma.ι_comp_desc _ _

theorem move_id (F : I → PositiveDiagram n) :
    move (F := F) (G := F) id (fun i => 𝟙 (F i)) = 𝟙 _ := by
  apply union_ext
  intro i
  rw [move_inj, Category.id_comp, Category.comp_id]
  rfl

theorem mapped_id (F : I → PositiveDiagram n) :
    mapped (F := F) (G := F) id (fun i => 𝟙 (F i)) = 𝟙 _ := by
  apply Sigma.hom_ext
  intro i
  rw [mapped_inj, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rfl

variable (t : J → K) (g : ∀ j, G j ⟶ H (t j))

theorem move_comp :
    move s f ≫ move t g = move (F := F) (G := H) (t ∘ s) (fun i => f i ≫ g (s i)) := by
  apply union_ext
  intro i
  rw [← Category.assoc, move_inj, Category.assoc, move_inj, move_inj, Category.assoc]
  rfl

theorem mapped_comp :
    mapped s f ≫ mapped t g = mapped (F := F) (G := H) (t ∘ s) (fun i => f i ≫ g (s i)) := by
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, mapped_inj, Category.assoc, mapped_inj,
    mapped_inj, Functor.map_comp, Category.assoc]
  rfl

theorem natural :
    mapped s f ≫ fromSum G = fromSum F ≫ (realization n).map (move s f) := by
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, mapped_inj, Category.assoc, inject_sum, ← Category.assoc,
    inject_sum, ← Functor.map_comp, ← Functor.map_comp, move_inj]

end Family

end
end WeakUnits.Geometry.Sites.MarkedCompletion
