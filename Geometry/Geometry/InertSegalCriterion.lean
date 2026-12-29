module
public import Geometry.IntrinsicDensity
public import Geometry.InjectiveDiagrams
public import WeakUnits.InertPastingTest
public import WeakUnits.ActualBinaryRestriction

@[expose] public section

/-! # The derived Kan unit gives the strict Segal restriction test on both sites -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Inert
variable {C : Theta.Cat} {W : Wide C} {d : ℕ}
open Pasting (KanObject HEquiv)

def outer (F : Full (theta d)) := (Sites.inclusion (site d)).op ⋙ F

theorem compare (F : PositiveDiagram W)
    (k : ∀ x, KanObject ((readPositive F).obj x)) :
    (readPositiveMap ((Right.initial W).app F)).Weak := by
  intro x
  exact Pasting.KanTest.detect (Right.first_weak F (op x)) (k x) (Right.fibrantValues F x)

theorem full_iff (F : Full (theta d)) (h : Sites.Fibrant F) :
    Right.segal (outer F) ↔ SegalFibrant (Support.thetaSystem d) (Sites.read F) := by
  have k : InjectiveFibrant (Sites.read F) := (fibrant_iff _).mp h
  have l (x) : KanObject ((readPositive (outer F)).obj x) := Site.object_kan k x
  exact (Right.segal_iff _).trans
    ((Globes.transfer_full _ l (Right.fibrantValues _) (compare _ l)).symm.trans
      (Globes.full_core_iff k).symm)

theorem pure_iff (F : PositiveDiagram (PureSite.arrows d))
    (k : Positive.Fibrant (readPositive F)) :
    Right.pureSegal F ↔
      SegalFibrant (PureSite.system d) (Augmented.presheaf (readPositive F)) := by
  have l := Probes.object_kan k
  exact (Right.pureSegal_iff _).trans
    ((Globes.transfer_pure _ l (Right.fibrantValues _) (compare _ l)).symm.trans
      (Globes.pure_core_iff (Augmented.extend_fibrant k)).symm)

end Inert
end
end WeakUnits.Geometry.Sites
