module
public import Geometry.MappingSpaceAction
public import Geometry.ContractIncoming

@[expose] public section

/-! # Moving a prescribed tuple of vertices through a relative prism -/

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

theorem evaluate_send (p : X ⟶ Y) (e : images p x = y) :
    Δ[m] ◁ sendMaps p x y e ≫ evaluateSimplex y = evaluateSimplex x ≫ p := by
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro z
  exact congrArg (fun v : Grid Y m j.unop.len => v.app (decode z.1) (Delta.ident _))
    (sendMaps_val p x y e z.2)

/-- The image of each prescribed vertex is constant for the whole prism. -/
def Stationary (u : Δ[1] ⊗ X ⟶ Y) (x : Vertices X m) (y : Vertices Y m) : Prop :=
  ∀ (i : Fin (m+1)) (n : ℕ) (t : (Δ[1] : SSet.{1}) _⦋n⦌),
    u.app (op ⦋n⦌) (t,cut X (Delta.drop n) (x i)) = cut Y (Delta.drop n) (y i)

def moveInput (x : Vertices X m) : Δ[m] ⊗ (Maps x ⊗ Δ[1]) ⟶ Δ[1] ⊗ X where
  app j := ↾fun z => (z.2.2,(evaluateSimplex x).app j (z.1,z.2.1))
  naturality i j d := by
    apply ConcreteCategory.hom_ext
    intro z
    have r := ConcreteCategory.congr_hom ((evaluateSimplex x).naturality d)
      ((z.1,z.2.1) : (Δ[m] ⊗ Maps x).obj i)
    exact Prod.ext rfl r

theorem move_fixed {u : Δ[1] ⊗ X ⟶ Y} (h : Stationary u x y) :
    Fixed y (moveInput x ≫ u) := by
  intro i
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro z
  exact (congrArg (fun a => u.app j (z.2,a)) ((evaluate_fixed x).app i z.1)).trans
    (h i _ z.2)

theorem move_start (x : Vertices X m) :
    Δ[m] ◁ SSet.ι₀ ≫ moveInput x = evaluateSimplex x ≫ endAt X 0 := rfl

theorem move_finish (x : Vertices X m) :
    Δ[m] ◁ SSet.ι₁ ≫ moveInput x = evaluateSimplex x ≫ endAt X 1 := rfl

end
end WeakUnits.Geometry.Rectangular
