module
public import WeakUnits.NativeRelative
public import WeakUnits.NerveTests
public import WeakUnits.OrdinarySection

@[expose] public section

/-! # The split comparison on ordinary localizations and all preorder tests -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

namespace Tower

open Cellular Erasure
open Theta.SmallObject
open Theta.Positive.Realization.Completion
namespace Replacement

open Representative (W₄ Morphism)
open Theta.Positive Theta.Positive.Realization
open Ordinary (RelFun)
variable {a : W₄ X} {b : W₄ Y} {c : W₄ Z} {f : Transform X Y} {g : Transform Y Z}

open Cells.Native.FourNerve
open Cells.FreeComparison (ambient)
open Ordinary (Relative)

open Ordinary (Iso EssentiallySurjective)
open Rezk (WeakLaws)
open Rezk.NerveTest (postcompose right_homotopy)

theorem withHoms_laws : WeakLaws withHoms where
  compose := Cells.FreeComparison.laws.compose
  cancel := Cells.FreeComparison.laws.cancel

theorem retraction :
    (∃ p : ∀ a, Iso models.loc a (realizationFunctor.induced.obj (sectionFunctor.induced.obj a)),
      ∀ {a b} (f : models.loc.Hom a b), models.loc.mul f (p b).to =
        models.loc.mul (p a).to (realizationFunctor.induced.map (sectionFunctor.induced.map f))) ∧
    EssentiallySurjective realizationFunctor.induced ∧
    (∀ a b, Function.Injective (sectionFunctor.induced.map (a := a) (b := b))) ∧
    ∀ a b, Function.Surjective (realizationFunctor.induced.map (a := sectionFunctor.obj a) (b := sectionFunctor.obj b)) :=
  Ordinary.ordinary_section realizationFunctor sectionFunctor section_chain.global

theorem split_tests (J : CutMaps.Thin) (k : Nat) :
    Function.RightInverse (postcompose sectionFunctor weak_laws withHoms_laws J k)
      (postcompose realizationFunctor withHoms_laws weak_laws J k) := by
  intro y
  exact Quotient.inductionOn y fun g => Quotient.sound
    (.rev (right_homotopy realizationFunctor sectionFunctor weak_laws section_chain g))
end Replacement
end Tower
end
end WeakUnits.Rewriting.Construction
