module
public import Geometry.FullyFaithfulTuples
public import Geometry.MappingSpaceAction

@[expose] public section

/-! # Full and faithful functors on the homotopy categories of diagrams -/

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

open Joyal (full)
open SegalFibre (Detected)
open SimplicialHo (diagrams)
variable {P : X _⦋0⦌ → Prop} {x : Vertices X m} {y : Vertices Y m}

namespace FullyFaithful
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk objEquiv)
variable {f : X ⟶ Y}

theorem mapping_bijective [X.Quasicategory] [Y.Quasicategory]
    (h : FullyFaithful f) (a b : X _⦋0⦌) :
    Function.Bijective ((mapHomotopyCategory f).map (X := mk a) (Y := mk b)) := by
  let e := edgeClasses (X := X) a b
  let d := edgeClasses (X := Y) (f.app _ a) (f.app _ b)
  have k : (mapHomotopyCategory f).map (X := mk a) (Y := mk b) =
      d ∘ SSet.mapπ₀ (onPair f a b) ∘ e.symm := by
    funext t
    obtain ⟨v,rfl⟩ := e.surjective t
    rw [Function.comp_apply,Function.comp_apply,Equiv.symm_apply_apply]
    exact (edgeClasses_natural f v).symm
  rw [k]
  exact d.bijective.comp ((h.pair a b).simplicial.comp e.symm.bijective)

theorem on_ho [X.Quasicategory] [Y.Quasicategory] (h : FullyFaithful f) :
    (mapHomotopyCategory f).Full ∧ (mapHomotopyCategory f).Faithful :=
  ⟨⟨fun {A B} => (h.mapping_bijective (objEquiv A) (objEquiv B)).2⟩,
    ⟨fun {A B} => (h.mapping_bijective (objEquiv A) (objEquiv B)).1⟩⟩

end FullyFaithful

open SSet (mapHomotopyCategory)

structure FullyFaithfulDiagrams (f : X ⟶ Y) : Prop where
  functor : FullyFaithful f
  diagrams : ∀ K : SSet.{1}, FullyFaithful ((ihom K).map f)

theorem FullyFaithfulDiagrams.on_ho [X.Quasicategory] [Y.Quasicategory]
    {f : X ⟶ Y} (h : FullyFaithfulDiagrams f) (K : SSet.{1}) :
    (mapHomotopyCategory ((ihom K).map f)).Full ∧ (mapHomotopyCategory ((ihom K).map f)).Faithful :=
  FullyFaithful.on_ho (f := (ihom K).map f) (h.diagrams K)

end
end WeakUnits.Geometry.Rectangular
