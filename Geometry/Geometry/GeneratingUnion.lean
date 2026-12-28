module
public import Geometry.FreeAttachingMaps
public import Geometry.PastingEquivalences

@[expose] public section

/-! # The attaching square for an arbitrary solution of the universal property -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Theta.Positive

open Theta.NerveStep
namespace FreeAttachment
variable {n : ℕ} {I : Type} {A B : SetPre (theta n)} {z y : (theta n).Obj}
variable {l : NatMap A B} {t : I → B.obj z}
    (h : GlobularTest.Pastes (Support.thetaSystem n) z l t)

abbrev union := h.segal.choose

theorem membership {x} (v : B.obj x) : (union h).has v ↔
    (∃ u, l.app u = v) ∨ (∃ i, ∃ f : (theta n).hom x z, B.res f (t i) = v) :=
  h.segal.choose_spec.1 v

def base : NatMap A (union h).asPre where
  app u := ⟨l.app u,(membership h _).mpr (.inl ⟨u,rfl⟩)⟩
  natural f u := Subtype.ext (l.natural f u)

def generators : NatMap (copies I (yo z)) (union h).asPre where
  app u := ⟨(names t).app u,(membership h _).mpr (.inr ⟨u.1,u.2,rfl⟩)⟩
  natural f u := Subtype.ext ((names t).natural f u)

theorem attachment :
    SmallObject.Attachment (rims I z).const (wall h).const (generators h).const (base h).const := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact Transform.ext fun _ _ u => Subtype.ext (boundaryValue h u).symm
  · intro x m u v e
    exact h.lower x (congrArg Subtype.val e)
  · intro x m u
    rcases (membership h u.val).mp u.property with ⟨a,e⟩|⟨i,f,e⟩
    · exact .inl ⟨a,Subtype.ext e⟩
    exact .inr ⟨⟨i,f⟩,Subtype.ext e⟩
  · intro x m u a e
    exact ⟨⟨u.1,u.2,((Support.thetaSystem n).proper_iff _).mpr
      ((h.boundary _ _).mp ⟨a,congrArg Subtype.val e.symm⟩)⟩,rfl⟩
  intro x m u v e p
  have au : (Support.thetaSystem n).active u.2 := by
    by_contra q
    obtain ⟨a,r⟩ := (h.boundary u.1 _).mpr q
    exact p ⟨a,Subtype.ext r⟩
  have av : (Support.thetaSystem n).active v.2 := by
    by_contra q
    obtain ⟨a,r⟩ := (h.boundary v.1 _).mpr q
    exact p ⟨a,(Subtype.ext r).trans e.symm⟩
  obtain ⟨p₁,p₂⟩ := h.separate u.1 v.1 u.2 v.2 au av (congrArg Subtype.val e)
  exact Sigma.ext p₁ (heq_of_eq p₂)

theorem lifting {T} (k : SegalFibrant (Support.thetaSystem n) T) :
    Pasting.TrivialFibration ((union h).embed.const.into T) :=
  (Entire.Segal.on_part _ _).mpr
    ((exact_mapping (top (union h))).mp (h.segal.choose_spec.2 _ (GlobularTest.local_iff.mpr k)))

end FreeAttachment
end
end WeakUnits.Geometry.Sites
