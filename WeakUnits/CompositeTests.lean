module
public import WeakUnits.DiagramGridSpan
public import WeakUnits.TamFourSection

@[expose] public section

/-! # From realization to folded and Tamsamani localization tests -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section


variable {C : Relative.{1,0}}
namespace SmallTests
open CutMaps (Thin)
open Rezk (Grid Table Spans Transformation WeakLaws NaturalChain)
open Rezk.NerveTest (postcompose)
variable {J K : Thin}

theorem narrow {F G : RelFun C C} (p : NaturalChain F G) (L : Edge C → Prop) :
    Linked (Ordinary.restrict F L) (Ordinary.restrict G L) := by
  induction p with
  | step e => exact .step ⟨e.atObj,e.we,fun a _ => e.square a trivial⟩
  | refl => exact .refl _
  | rev _ h => exact .rev h
  | join _ _ h j => exact .join h j

variable (F : RelFun withHoms C) (Q : RelFun C withHoms)
    (p : NaturalChain (realizationFunctor.follow sectionFunctor) (F.follow Q))
    (q : NaturalChain (.identity C) (Q.follow F))

include p

theorem finite_plus : FiniteTest F Q :=
  fun l => .join (words l) (narrow p _)

theorem paths (A : Grid withHoms J K) :
    Rezk.Path A (Rezk.send Q (Rezk.send F A)) :=
  .join (Rezk.left_paths _ _ withHoms_laws (spans _ _) A) (p.tests A)

include q

theorem ordinary_plus : Ordinary.Equivalence F.induced :=
  ordinary_comparison _ _ (finite_plus F Q p) q.global

open Tamsamani (pcMap)
open Rezk (nerveMap level)
variable (laws : WeakLaws C)
include laws

theorem components_plus (k : Nat) :
    Function.Injective (pcMap (nerveMap F) (level k)) ∧
    Function.Surjective (pcMap (nerveMap F) (level k)) := by
  have l : Function.LeftInverse (pcMap (nerveMap Q) (level k)) (pcMap (nerveMap F) (level k)) := by
    intro x
    exact Quotient.inductionOn x fun a =>
      (Rezk.Path.components (k := k) withHoms_laws (paths F Q p a)).symm
  have r : Function.RightInverse (pcMap (nerveMap Q) (level k)) (pcMap (nerveMap F) (level k)) := by
    intro x
    exact Quotient.inductionOn x fun a => (Rezk.Path.components (k := k) laws (q.tests a)).symm
  exact ⟨l.injective,r.surjective⟩

theorem tests_plus (J : Thin) (k : Nat) :
    Function.Injective (postcompose F withHoms_laws laws J k) ∧
    Function.Surjective (postcompose F withHoms_laws laws J k) := by
  have l : Function.LeftInverse (postcompose Q laws withHoms_laws J k)
      (postcompose F withHoms_laws laws J k) := by
    intro x
    induction x using Quotient.inductionOn with | _ f =>
    obtain ⟨A,rfl,_⟩ := Rezk.NerveTest.unique_realization f
    exact Quotient.sound (.rev (Rezk.NerveTest.prism_of withHoms_laws (paths F Q p A)))
  have r : Function.RightInverse (postcompose Q laws withHoms_laws J k)
      (postcompose F withHoms_laws laws J k) := by
    intro x
    exact Quotient.inductionOn x fun f => Quotient.sound
      (.rev (Rezk.NerveTest.right_homotopy F Q laws q f))
  exact ⟨l.injective,r.surjective⟩

end SmallTests

end
end WeakUnits.Theta.Indexed
