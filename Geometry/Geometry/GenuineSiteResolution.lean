module
public import Geometry.PositiveSiteLifting

@[expose] public section

/-! # A functorial fibrant target for computing the derived mapping test -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Inert
variable {C : Theta.Cat} {W : Wide C} {d : ℕ}
open Pasting (KanObject HEquiv)

def resolve (W : Wide C) := Right.models W ⋙ Right.resolution W

def unit (W : Wide C) : 𝟭 (PositiveDiagram W) ⟶ resolve W :=
  Right.initial W ≫ Functor.whiskerLeft (Right.models W) (Right.inclusionMap W)

theorem unit_mono (F : PositiveDiagram W) : Mono ((unit W).app F) := by
  have m := Right.first_mono F
  have l := Right.inclusion_mono ((Right.models W).obj F)
  exact ⟨by
    intro Z a b e
    apply m.right_cancellation
    apply l.right_cancellation
    rw [Category.assoc,Category.assoc]
    exact e⟩

theorem unit_weak (F : PositiveDiagram W) (x) : Small.weak (((unit W).app F).app x) := by
  apply (Small.weak_iff _).mpr
  exact Pasting.KanTest.comp (Right.first_weak F x)
    (Right.inclusion_weak ((Right.models W).obj F) x)

theorem resolved (F : PositiveDiagram W) : Injective ((resolve W).obj F) :=
  (inj_iff _).mpr (Ran.replaced (Right.fibrantValues F))

theorem resolved_test (F : PositiveDiagram (PureSite.arrows d)) :
    Right.pureSegal F ↔ Right.pureSegal ((resolve _).obj F) := by
  rw [pure_test _ (resolved F),Globes.pure_core_iff
    (Augmented.extend_fibrant ((inj_iff _).mp (resolved F)))]
  have a := Right.fibrantValues F
  exact (Right.pureSegal_iff F).trans
    (Globes.transfer_pure (Ran.eta _) a (Probes.object_kan (Ran.replaced a)) (Ran.unit_id _))

end Inert
end
end WeakUnits.Geometry.Sites
