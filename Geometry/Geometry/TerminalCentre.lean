module
public import Geometry.TerminalSlide

@[expose] public section

/-! # A chosen arrow and a contraction of every parametrized family to it -/

namespace WeakUnits.Geometry.Localization.TerminalPrism
open CategoryTheory Opposite MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open Tamsamani (Delta)
open Large (encode decode simplex delta)
open Joyal.Alternating (cut cut_comp cut_map)
open Joyal.Prism (atPoint endAt stamp)
open Rectangular (pairVertices MappingSpace Maps Fixed evaluateSimplex evaluate_fixed)
variable {X Y : SSet.{1}} {x t : X _⦋0⦌} {n k : ℕ}

open Rectangular (classified classifying classifying_pre classifying_evaluate
  evaluate_classifying)
variable (p : TerminalPrism X t) (x : X _⦋0⦌)

def centre (P : SSet.{1}) : Δ[1] ⊗ P ⟶ X where
  app j := ↾fun z => p.move.app j (z.1,point (X := X) x j.unop.len)
  naturality i j d := by
    apply ConcreteCategory.hom_ext
    intro z
    have b := cut_comp (X := X) (delta d.unop) (Delta.drop i.unop.len) x
    unfold cut at b
    rw [Large.simplex_delta] at b
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (p.move.naturality d)
      ((z.1,point (X := X) x i.unop.len) : (Δ[1] ⊗ X).obj i))
    exact congrArg (p.move.app j) (Prod.ext rfl b.symm)

theorem centre_fixed (P : SSet.{1}) : Fixed (ends X x t) (centre p x P) := by
  intro i
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro z
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with rfl | rfl
  · exact p.at_zero (point (X := X) x j.unop.len)
  exact p.at_one (point (X := X) x j.unop.len)

def chosen : Δ[0] ⟶ incoming X x t := classifying (centre_fixed p x _)

def forget (K : SSet.{1}) : K ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from K

theorem slide_start :
    Δ[1] ◁ SSet.ι₀ ≫ firstInput x t ≫ p.move = ev X x t := by
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro z
  change p.move.app j (meet z.1 (level 0 j.unop.len),(ev X x t).app j z) = _
  rw [meet_zero]
  exact p.at_zero _

theorem slide_middle :
    Δ[1] ◁ SSet.ι₁ ≫ firstInput x t ≫ p.move =
    Δ[1] ◁ SSet.ι₁ ≫ lastInput x t ≫ p.move := by
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro z
  change p.move.app j (meet z.1 (level 1 j.unop.len),(ev X x t).app j z) =
    p.move.app j (z.1,(ev X x t).app j (meet z.1 (level 1 j.unop.len),z.2))
  rw [meet_one]
  rfl

theorem slide_finish :
    Δ[1] ◁ SSet.ι₀ ≫ lastInput x t ≫ p.move =
      Δ[1] ◁ forget (incoming X x t) ≫ centre p x Δ[0] := by
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro z
  change p.move.app j (z.1,(ev X x t).app j (meet z.1 (level 0 j.unop.len),z.2)) = _
  erw [meet_zero,ev_start]
  rfl

end
end WeakUnits.Geometry.Localization.TerminalPrism
