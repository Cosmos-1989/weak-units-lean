module
public import Geometry.PrismMinimum

@[expose] public section

/-! # Two homotopies with fixed endpoints on the whole space of arrows into a terminal vertex -/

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

abbrev incoming (X : SSet.{1}) (x t : X _⦋0⦌) := MappingSpace X x t

abbrev ends (X : SSet.{1}) (x t : X _⦋0⦌) := pairVertices (X := X) x t

abbrev ev (X : SSet.{1}) (x t : X _⦋0⦌) := evaluateSimplex (ends X x t)

theorem ev_start (z : (incoming X x t) _⦋n⦌) :
    (ev X x t).app (op ⦋n⦌) (level 0 n,z) = point (X := X) x n :=
  (evaluate_fixed (ends X x t)).app 0 z

theorem ev_finish (z : (incoming X x t) _⦋n⦌) :
    (ev X x t).app (op ⦋n⦌) (level 1 n,z) = point (X := X) t n :=
  (evaluate_fixed (ends X x t)).app 1 z

/-- At parameters s,r send an arrow g to the contraction at time min(s,r) of g(s). -/
def firstInput (x t : X _⦋0⦌) : Δ[1] ⊗ (incoming X x t ⊗ Δ[1]) ⟶ Δ[1] ⊗ X where
  app j := ↾fun z => (meet z.1 z.2.2,(ev X x t).app j (z.1,z.2.1))
  naturality i j d := by
    apply ConcreteCategory.hom_ext
    intro z
    have r := ConcreteCategory.congr_hom ((ev X x t).naturality d)
      ((z.1,z.2.1) : (Δ[1] ⊗ incoming X x t).obj i)
    exact Prod.ext rfl r

/-- At parameters s,r send g to the contraction at time s of g(min(s,r)). -/
def lastInput (x t : X _⦋0⦌) : Δ[1] ⊗ (incoming X x t ⊗ Δ[1]) ⟶ Δ[1] ⊗ X where
  app j := ↾fun z => (z.1,(ev X x t).app j (meet z.1 z.2.2,z.2.1))
  naturality i j d := by
    apply ConcreteCategory.hom_ext
    intro z
    have r := ConcreteCategory.congr_hom ((ev X x t).naturality d)
      ((meet z.1 z.2.2,z.2.1) : (Δ[1] ⊗ incoming X x t).obj i)
    exact Prod.ext rfl r

variable (p : TerminalPrism X t) (x : X _⦋0⦌)

theorem first_fixed : Fixed (ends X x t) (firstInput x t ≫ p.move) := by
  intro i
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro z
  let n := j.unop.len
  change p.move.app j (meet (level i n) z.2,(ev X x t).app j (level i n,z.1)) =
    point (X := X) (ends X x t i) n
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with rfl | rfl
  · erw [zero_meet,at_zero,ev_start]
    rfl
  erw [ev_finish,at_terminal]
  rfl

theorem last_fixed : Fixed (ends X x t) (lastInput x t ≫ p.move) := by
  intro i
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro z
  let n := j.unop.len
  change p.move.app j (level i n,(ev X x t).app j (meet (level i n) z.2,z.1)) =
    point (X := X) (ends X x t i) n
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with rfl | rfl
  · erw [zero_meet,at_zero,ev_start]
    rfl
  erw [at_one]
  rfl

end
end WeakUnits.Geometry.Localization.TerminalPrism
