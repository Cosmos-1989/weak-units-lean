module
public import Geometry.StrictBoundaryPushouts
public import Geometry.UniversalAmalgamation

@[expose] public section

/-! # The prescribed attaching functors of all strict boundaries -/
namespace WeakUnits.Geometry.Unital.Boundaries
open CategoryTheory Limits
open Theta Theta.Site StrictTower
noncomputable section
variable {V : StrictTower.Cartesian} {n : ℕ} {P : Tests V n}
    {u v z w : (theta n).Obj}
    (h : P.ForFaces u v) (R : P.Shell z) (D : P.Ball z) (S : P.Shell w)
    (d : GlobeFaces (Support.thetaSystem n) z w)

open Rewriting.Computad Sites.FreeAttachment Theta.NerveStep
variable {I : Type} {X Y : Base V}
    (B : P.Ball w) (a : I → Bool → (globe P z ⟶ X))

def assigns (m : I → (rim S ⟶ X)) : Prop := ∀ i e, side S d e ≫ m i = a i e

def family (m : I → (rim S ⟶ X)) : NatMap (walls I w) (P.nerve X.val) :=
  combine (fun i => S.evaluate (m i))

theorem face_test (m : I → (rim S ⟶ X)) :
    HasFaces (A := P.nerve X.val) d a (family S m) ↔ assigns S d a m := Iff.rfl

include h in
theorem unique_assignment (b : ∃! v, HasFaces (A := P.nerve X.val) d a v) :
    ∃! m, assigns S d a m := by
  obtain ⟨v,k,_⟩ := b
  let p i := (summand i (Tests.Shell.boundary w)).seq v
  let m : I → (rim S ⟶ X) := fun i => S.realize h (p i)
  have e : family S m = v := by
    apply NatMap.ext
    rintro x ⟨i,f⟩
    exact congrArg (fun r : NatMap (Tests.Shell.boundary w) (P.nerve X.val) => r.app f)
      (S.represents h (p i))
  have j := (face_test S d a m).mp (e.symm ▸ k)
  exact ⟨m,j,fun g t => funext fun i =>
    S.unique h d fun r => (t i r).trans (j i r).symm⟩

variable {a} {m : I → (rim S ⟶ X)} (r : assigns S d a m)
include r in
theorem condition (l : X ⟶ Y) (t : I → (globe P w ⟶ Y)) :
    (∀ i, inc h S B ≫ t i = m i ≫ l) ↔
      ∀ i e, (P.on (d.face e) : globe P z ⟶ globe P w) ≫ t i = a i e ≫ l := by
  constructor
  · intro k i e
    exact ((S.compatible h d B (m i) (t i) l).mp (k i) e).trans
      (congrArg (fun g => g ≫ l) (r i e))
  intro k i
  exact (S.compatible h d B (m i) (t i) l).mpr fun e =>
    (k i e).trans (congrArg (fun g => g ≫ l) (r i e)).symm

end
end WeakUnits.Geometry.Unital.Boundaries
