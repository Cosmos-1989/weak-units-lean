module
public import Geometry.TupleHomotopy
public import Geometry.LocalizationPrism

@[expose] public section

/-! # Relative uniqueness of the action on simplex spaces over the original vertices -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan hiding cut
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open Ho (horizontal horizontalMap)
open SimplicialHo (Categorical Inverses Related)
open MonoidalCategory MonoidalClosed
variable {m n k l : ℕ} {A B : Space.{1} 1} {X Y Z : SSet.{1}}

open SegalFibre (strings)
open MG (endsOf)
open SSet (π₀ Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
variable {a b : X _⦋0⦌}
open Large (encode decode)
open Joyal.Prism (endAt)
variable {x : Vertices X m} {y : Vertices Y m} {p q : X ⟶ Y}

variable {V : SSet.{1}} {W : V _⦋1⦌ → Prop} {j : V ⟶ X}

def constantPrism (f : V ⟶ Y) : Δ[1] ⊗ V ⟶ Y where
  app _ := ↾fun z => f.app _ z.2
  naturality _ _ d := by
    apply ConcreteCategory.hom_ext
    intro z
    exact ConcreteCategory.congr_hom (f.naturality d) z.2

theorem stationary_over (x : Vertices X m) {u : Δ[1] ⊗ X ⟶ Y}
    (e : images p x = y) (r : Δ[1] ◁ j ≫ u = constantPrism (j ≫ p))
    (s : ∀ i, ∃ a, j.app _ a = x i) : Stationary u x y := by
  intro i n t
  obtain ⟨a,k⟩ := s i
  have b := ConcreteCategory.congr_hom (NatTrans.congr_app r (op ⦋n⦌))
    ((t,cut V (Delta.drop n) a) : (Δ[1] ⊗ V) _⦋n⦌)
  change u.app _ (t,j.app _ (cut V (Delta.drop n) a)) =
    p.app _ (j.app _ (cut V (Delta.drop n) a)) at b
  rw [cut_map, k, cut_map] at b
  exact b.trans (congrArg (cut Y (Delta.drop n)) (congrFun e i))

theorem over_original [Mono j] [Y.Quasicategory]
    (a : Joyal.Marked.IsLocalization W j) (r : j ≫ p = j ≫ q)
    (e : images p x = y) (v : images q x = y) (s : ∀ i, ∃ z, j.app _ z = x i) :
    Nonempty (SSet.Homotopy (sendMaps p x y e) (sendMaps q x y v)) := by
  obtain ⟨u,l,b,h⟩ := a.directed_extension p q (constantPrism (j ≫ p)) rfl r
  exact ⟨onTuples (stationary_over x e h s) e v l b⟩

end
end WeakUnits.Geometry.Rectangular
