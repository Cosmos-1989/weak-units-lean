module
public import WeakUnits.OrderLifting

@[expose] public section

/-! # Induction over the principal generator counts in a free nerve -/
namespace WeakUnits.Theta
open Site
namespace Expansion

open Collapse
variable {n : Nat} {K L : SetPre (theta n)} {p : NatMap K L}
    {a b : (theta n).Obj} {r : K.obj (topGlobe n).obj}


theorem weight_wf : WellFounded Weight.lt := by
  constructor
  rintro ⟨i,j,k⟩
  induction i using Nat.strongRecOn generalizing j k with
  | ind i ih =>
    induction j using Nat.strongRecOn generalizing k with
    | ind j jh =>
      induction k using Nat.strongRecOn with
      | ind k kh =>
        apply Acc.intro
        rintro ⟨a,b,c⟩ l
        change a < i ∨ (a = i ∧ b < j) ∨ (a = i ∧ b = j ∧ c < k) at l
        rcases l with h|⟨rfl,h⟩|⟨rfl,rfl,h⟩
        · exact ih _ h _ _
        · exact jh _ h _
        exact kh _ h

structure Stage (A : Part K) (p : NatMap K L) : Prop where
  strict : StrictSegal (Support.thetaSystem n) K
  target : StrictSegal (Support.thetaSystem n) L
  reduced : Reduced p
  starts : ∀ r, A.has r → OnTotal p r
  fresh : ∀ r, ¬ A.has r → Nondegenerate (Support.thetaSystem n) K r ∧
    Fibre.Rigid L (p.app r) ∧ Join.Conical (Fibre.proper K r) ∧
    Join.Conical (Fibre.proper L (p.app r))

namespace Stage
variable {A : Part K} (d : Stage A p) (W : Weights A)
include d W

theorem ascend (e : ¬ A.has r)
    (h : ∀ t, (W.count t).lt (W.count r) → OnTotal p t) :
    Reduced.Up (p := p) d.reduced r := by
  intro q b f k
  apply from_globes d.strict d.target _ f k.1 _ k.2
  intro g i u t
  apply over_globe u
  by_cases z : A.has (K.res i q.val.label)
  · exact d.starts _ (A.stable _ z)
  apply h
  have lt : (Support.thetaSystem n).size g < (Support.thetaSystem n).size q.val.shape := by
    apply Nat.lt_of_le_of_ne ((Support.thetaSystem n).le t)
    intro v
    exact q.property (((Support.thetaSystem n).rigid t v).1 ▸ u)
  have a := W.decrease i q.val.label (q.val.outside W e).1 q.val.nd t lt z
  rw [q.val.over] at a
  exact a

theorem on_totals (r : K.obj (topGlobe n).obj) : OnTotal p r := by
  induction r using (InvImage.wf W.count weight_wf).induction with
  | h r ih =>
    by_cases e : A.has r
    · exact d.starts r e
    obtain ⟨k,m,u,v⟩ := d.fresh r e
    exact Reduced.onTotal d.reduced (Reduced.orders d.reduced (d.ascend W e ih) m u v) k

theorem cartesian (s : K.obj a) : Cartesian (Support.thetaSystem n) p s :=
  from_globes d.strict d.target fun _ g _ => over_globe g (d.on_totals W _)
end Stage
end Expansion
end WeakUnits.Theta
