module
public import Geometry.FixedVertexPullback

@[expose] public section

/-! # Mapping spaces as strict fibres of the arrow quasicategory -/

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

open CategoryTheory.Limits
open SimplicialHo (diagrams)

/-- Restriction to source and target of an arrow. -/
def endpoints (X : SSet.{1}) : diagrams Δ[1] X ⟶ X ⨯ X :=
  Limits.prod.lift (atVertex (m := 1) X 0) (atVertex (m := 1) X 1)

def pointPair (a b : X _⦋0⦌) : ⊤_ SSet.{1} ⟶ X ⨯ X :=
  Limits.prod.lift (SSet.const a) (SSet.const b)

theorem endpoint_pullback (x : Vertices X 1) :
    IsPullback (includeMaps x) (Limits.terminal.from _)
      (endpoints X) (pointPair (X := X) (x 0) (x 1)) := by
  apply pullback_of_fixed
  intro P p u
  have fst : p ≫ endpoints X ≫ Limits.prod.fst =
      side P (m := 1) 0 ≫ MonoidalClosed.uncurry p := by
    rw [endpoints,Limits.prod.lift_fst,atVertex_comp]
  have snd : p ≫ endpoints X ≫ Limits.prod.snd =
      side P (m := 1) 1 ≫ MonoidalClosed.uncurry p := by
    rw [endpoints,Limits.prod.lift_snd,atVertex_comp]
  have h₀ : u ≫ pointPair (X := X) (x 0) (x 1) ≫ Limits.prod.fst = SSet.const (x 0) := by
    rw [pointPair,Limits.prod.lift_fst,SSet.comp_const]
  have h₁ : u ≫ pointPair (X := X) (x 0) (x 1) ≫ Limits.prod.snd = SSet.const (x 1) := by
    rw [pointPair,Limits.prod.lift_snd,SSet.comp_const]
  constructor
  · intro h i
    have l := congrArg (fun p => p ≫ Limits.prod.fst) h
    have r := congrArg (fun p => p ≫ Limits.prod.snd) h
    rw [Category.assoc,Category.assoc,fst,h₀] at l
    rw [Category.assoc,Category.assoc,snd,h₁] at r
    have w : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases w i with rfl | rfl
    · exact l
    exact r
  intro h
  apply Limits.prod.hom_ext
  · rw [Category.assoc,Category.assoc,fst,h₀]
    exact h 0
  rw [Category.assoc,Category.assoc,snd,h₁]
  exact h 1

def pairVertices (a b : X _⦋0⦌) : Vertices X 1 := fun i => if i.val = 0 then a else b

abbrev MappingSpace (X : SSet.{1}) (a b : X _⦋0⦌) := Maps (pairVertices (X := X) a b)

theorem mapping_space [X.Quasicategory] (a b : X _⦋0⦌) :
    (diagrams Δ[1] X).Quasicategory ∧ SSet.KanComplex (MappingSpace X a b) ∧
    IsPullback (includeMaps (pairVertices (X := X) a b)) (Limits.terminal.from _)
      (endpoints X) (pointPair (X := X) a b) :=
  ⟨SimplicialHo.diagrams_quasi _ _,maps_kan _,endpoint_pullback _⟩

end
end WeakUnits.Geometry.Rectangular
