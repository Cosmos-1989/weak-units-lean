module
public import Geometry.CylinderMappingTest

@[expose] public section

/-! # The three derived restrictions from the actual completed pushout -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site


open Theta.Positive
namespace MarkedCompletion
open Cylinders
open Disks (globes)
variable {n : ℕ} {P Q R : Positive.Space (site n)}
    (A : Marking (globes n) P) {D : Marking (globes n) Q} {E : Marking (globes n) R}

structure Equivalent {X Y : SSet.{0}} (f : X ⟶ Y) : Prop where
  simplicial : Large.IsHomotopyEquivalence f
  weak : Small.weak f
  realized : Standard.Equivalence f

theorem equivalent {X Y : SSet.{0}} {f : X ⟶ Y} (h : Pasting.HEquiv (extract f)) :
    Equivalent f :=
  let w := (Small.weak_iff f).mpr (Pasting.KanTest.of_equiv h)
  ⟨Small.equivalence.mpr h,w,Small.weak_realization f w⟩

structure Compared (T : Full (theta n)) : Prop where
  trivial : Small.Trivial (project A T)
  project : Equivalent (project A T)
  fibrewise : Fibrewise.Universal (SSet.toTop.map (MarkedCompletion.project A T)).hom
  derived : Equivalent (derived A T)
  pureSite : Equivalent (forget A T)
  rectangle : Equivalent (rows A T)
  sites : MarkedCompletion.derived A T ≫ forget A T ≫ rows A T = rectangular A T
  positive : Equivalent (MarkedCompletion.project A T ≫ MarkedCompletion.derived A T)
  pure : Equivalent (MarkedCompletion.project A T ≫ MarkedCompletion.derived A T ≫ forget A T)
  grid : Equivalent (MarkedCompletion.project A T ≫ rectangular A T)

theorem compare {T : Full (theta n)} (k : Complete T) : Compared A T := by
  have e := (complete_iff _).mp k
  have a := Pasting.HEquiv.of_trivial (lifting A _ e)
  have b := PureSite.include_equiv A e.fibrant
  have c := PureSite.down_equiv A e.fibrant
  have d := PureSite.markedRows_equiv A (read T) e.fibrant
  exact ⟨trivial A T k,equivalent a,project_deformation A T k,equivalent b,equivalent c,
    equivalent d,factors A T,equivalent (a.comp b),equivalent (a.comp (b.comp c)),
    equivalent (a.comp (Disks.marked_rect A (read T) e.fibrant))⟩

structure Result : Prop where
  cylinders : Formula (marks A)
  strict_unit : CategoryTheory.Mono (unit A)
  target : Complete (completed A)
  positive : Realization.Presents A (label A) (labelled A)
  mappings : ∀ T, Complete T → Compared A T

theorem result : Result A :=
  ⟨formula A,mono A,complete A,presents A,fun _ k => compare A k⟩

end MarkedCompletion
end
end WeakUnits.Geometry.Sites
