module
public import Geometry.PresheafCopies
public import WeakUnits.ComputadSpecification

@[expose] public section

/-! # The unique attaching map determined by the lower nerve and generating cells -/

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

abbrev walls (I : Type) (z : (theta n).Obj) :=
  copies I ((Support.thetaSystem n).proper z).asPre

abbrev names (t : I → B.obj z) : NatMap (copies I (yo z)) B :=
  combine (fun i => Site.yoneda B (t i))

include h in
theorem faces {x} (u : (walls I z).obj x) :
    ∃ a, l.app a = B.res u.2.val (t u.1) :=
  (h.boundary _ _).mpr (((Support.thetaSystem n).proper_iff _).mp u.2.property)

def wall : NatMap (walls I z) A where
  app u := (faces h u).choose
  natural := by
    intro x v f u
    apply h.lower x
    refine (faces h _).choose_spec.trans ?_
    rw [l.natural, (faces h u).choose_spec]
    exact (B.comp f u.2.val (t u.1)).symm

theorem boundaryValue {x} (u : (walls I z).obj x) :
    l.app ((wall h).app u) = B.res u.2.val (t u.1) := (faces h u).choose_spec

theorem compatible : (rims I z).seq (names t) = (wall h).seq l :=
  NatMap.ext (fun u => (boundaryValue h u).symm)

theorem determined (v : NatMap (walls I z) A)
    (p : (rims I z).seq (names t) = v.seq l) : v = wall h := by
  apply NatMap.ext
  intro x u
  apply h.lower x
  exact congrArg (fun k : NatMap (walls I z) B => k.app u)
    (p.symm.trans (compatible h))

theorem side {d : GlobeFaces (Support.thetaSystem n) y z} {a : I → Bool → A.obj y}
    (k : GlobularTest.Free d l t a) (i : I) (e : Bool)
    (q : ((Support.thetaSystem n).proper z).has (d.face e)) :
    (wall h).app (x := y) ⟨i,d.face e,q⟩ = a i e :=
  h.lower _ ((boundaryValue h _).trans (k.sides i e))

end FreeAttachment
end
end WeakUnits.Geometry.Sites
