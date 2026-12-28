module
public import Geometry.HorizontalFibreMaps

@[expose] public section

/-! # Restriction of a parametrized simplex to all its vertices -/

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

open SegalFibre (strings push Detected detect_string)

open Large (encode decode simplex delta)
variable {P Q : SSet.{1}} {x : Vertices X m}

def side (P : SSet.{1}) (i : Fin (m+1)) : P ⟶ Δ[m] ⊗ P where
  app j := ↾fun t => (encode (stationary i j.unop.len),t)
  naturality _ _ _ := rfl

def Fixed (x : Vertices X m) (f : Δ[m] ⊗ P ⟶ X) : Prop :=
  ∀ i, side P i ≫ f = SSet.const (x i)

theorem Fixed.app {f : Δ[m] ⊗ P ⟶ X} (h : Fixed x f) (i : Fin (m+1)) (z : P _⦋k⦌) :
    f.app (op ⦋k⦌) (encode (stationary i k),z) = cut X (Delta.drop k) (x i) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (h i) (op ⦋k⦌)) z

theorem side_pre (p : Q ⟶ P) (i : Fin (m+1)) :
    side Q i ≫ Δ[m] ◁ p = p ≫ side P i := rfl

theorem Fixed.pre {f : Δ[m] ⊗ P ⟶ X} (h : Fixed x f) (p : Q ⟶ P) :
    Fixed x (Δ[m] ◁ p ≫ f) := by
  intro i
  rw [← Category.assoc,side_pre,Category.assoc,h i]
  rfl

/-- Vertical edges are degenerate because the entire vertex face is constant. -/
def onParameter {f : Δ[m] ⊗ P ⟶ X} (h : Fixed x f) (z : P _⦋n⦌) : Grid X m n where
  app {k} a b := f.app (op ⦋k⦌) (encode a,cut P b z)
  nat {k l} d a b := by
    rw [← cut_map f d,← cut_comp d b]
    rfl
  inv i b := by
    rw [h.app i,sigma_drop]
    exact Joyal.isoEdge_id _

theorem parameter_over {f : Δ[m] ⊗ P ⟶ X} (h : Fixed x f) (z : P _⦋n⦌) :
    Tamsamani.Over (n := 0) (nerve X) (asTuple x) (p := ()) (onParameter h z) := by
  intro i
  apply Grid.ext
  intro k a b
  rw [Delta.to_zero a]
  exact h.app i (cut P b z)

def classifying {f : Δ[m] ⊗ P ⟶ X} (h : Fixed x f) : P ⟶ Maps x where
  app j := ↾fun z => ⟨onParameter h z,parameter_over h z⟩
  naturality p q d := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Grid.ext
    intro k a b
    have r := cut_comp (X := P) b (delta d.unop) z
    unfold cut at r
    rw [Large.simplex_delta] at r
    exact congrArg (fun t => f.app (op ⦋k⦌) (encode a,t)) r

end
end WeakUnits.Geometry.Rectangular
