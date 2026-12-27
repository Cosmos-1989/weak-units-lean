module
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

/-! # Transport and annihilation in the fundamental group -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite

noncomputable section
namespace Loops

open FundamentalGroupoidFunctor
variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

theorem bijective (e : ContinuousMap.HomotopyEquiv A B) (x : A) :
    Function.Bijective (FundamentalGroup.map e.toFun x) := by
  let F := equivOfHomotopyEquiv e
  constructor
  · intro a b h
    apply End.ext
    apply F.functor.map_injective
    exact congrArg End.asHom h
  · intro b
    obtain ⟨p,hp⟩ := F.fullyFaithfulFunctor.map_surjective
      (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk x) b.asHom
    exact ⟨.of p,End.ext hp⟩

theorem powers {x : A} (e : ContinuousMap.HomotopyEquiv A B) (g : FundamentalGroup A x)
    (h : Function.Injective (fun n : ℤ => g ^ n)) :
    Function.Injective (fun n : ℤ => (FundamentalGroup.map e.toFun x g) ^ n) := by
  intro i j h'
  apply h
  apply (bijective e x).injective
  simpa only [map_zpow] using h'

theorem along {f g : C(A,B)} (h : f.Homotopic g) {x : A} (p : FundamentalGroup A x)
    (hp : FundamentalGroup.map g x p = 1) : FundamentalGroup.map f x p = 1 := by
  let t := homotopicMapsNatIso h.some
  have he : (FundamentalGroupoid.map g).map p.asHom = 𝟙 _ := congrArg End.asHom hp
  apply End.ext
  change (FundamentalGroupoid.map f).map p.asHom = 𝟙 _
  apply (cancel_mono (t.app (FundamentalGroupoid.mk x))).mp
  rw [t.naturality,he,Category.comp_id,Category.id_comp]

theorem comp (f : C(A,B)) (g : C(B,C)) {x : A} (p : FundamentalGroup A x) :
    FundamentalGroup.map (g.comp f) x p =
      FundamentalGroup.map g (f x) (FundamentalGroup.map f x p) := by
  apply End.ext
  change p.toPath.map (g.comp f) = (p.toPath.map f).map g
  obtain ⟨a,ha⟩ := Path.Homotopic.Quotient.mk_surjective p.toPath
  rw [← ha]
  rfl

theorem through [SimplyConnectedSpace B] (f : C(A,B)) (g : C(B,C)) {x : A}
    (p : FundamentalGroup A x) : FundamentalGroup.map (g.comp f) x p = 1 := by
  rw [comp,Subsingleton.elim (FundamentalGroup.map f x p) 1,map_one]

theorem not_simple {x : A} {p : FundamentalGroup A x}
    (h : Function.Injective (fun n : ℤ => p ^ n)) : ¬ SimplyConnectedSpace A := by
  intro hc
  exact zero_ne_one (α := ℤ) (h (Subsingleton.elim _ _))

end Loops

end
end WeakUnits.Geometry
