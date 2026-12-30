module
public import Geometry.WreathProjectionSpaces
public import Geometry.GridModels

@[expose] public section

/-! # Checking trivial fibrations at all tuples of finite ordinals -/
namespace WeakUnits.Geometry.Multi.Resolution
open CategoryTheory Opposite
open scoped Simplicial
open Ordinary (Relative RelFun Change Zigzag)
open Localization.Wreath.Resolution (Family folded_families)
noncomputable section
universe i j
variable {n : ℕ} {I : Relative.{i,j}}
def applyTo {C D : Relative.{1,0}} {A B : RelFun I C} (p : Change A B) (F : RelFun C D) :
    Change (A.follow F) (B.follow F) where
  val x := F.map (p.val x)
  weak x := F.weak _ (p.weak x)
  natural f := (F.mul _ _).symm.trans ((congrArg F.map (p.natural f)).trans (F.mul _ _))

def Projects {A B : RelFun I (complete n)} (p : Change A B) :=
  ∀ x t, Small.Trivial ((p.val x).hom.app t)

theorem projects_iff {A B : RelFun I (complete n)} (p : Change A B) :
    Projects p ↔ Family (applyTo p (toSites n)) := by
  rw [Localization.Wreath.Resolution.family_iff]
  refine ⟨fun h x i => h x (op (tuple n i.unop)),fun h x i => ?_⟩
  obtain ⟨s,e⟩ := tuple_onto i.unop
  change Small.Trivial ((p.val x).hom.app (op i.unop))
  rw [← e]
  exact h x (op s)

theorem inverse {A B : RelFun I (Sites.foldedModels n)} (p : Change A B) (h : Family p) :
    Projects (applyTo p (sites_iso n).inverse) := by
  rw [projects_iff]
  change Family (applyTo p ((sites_iso n).inverse.follow (toSites n)))
  rw [(sites_iso n).inv_forward]
  exact h

end
end WeakUnits.Geometry.Multi.Resolution
