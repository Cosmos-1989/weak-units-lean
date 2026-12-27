module
public import WeakUnits.PastingTowerTest

@[expose] public section

/-! # Changing the identification of the lower skeleton -/
namespace WeakUnits.Theta
open Site GlobularTest
noncomputable section
namespace NerveStep
variable {n : Nat} {K L H H' : SetPre (theta n)} {I : Type} {z w : (theta n).Obj}
    (s : NerveStep L H I w) (d : GlobeFaces (Support.thetaSystem n) z w)
    (q : SetIso K L) {a : I → Bool → K.obj z}
/-- Only the identification of the old part changes. -/
def rebase : NerveStep K H I w where
  old := s.old
  start := s.start.trans q.symm
  domain := s.domain
  attachment := s.attachment
  tested := s.tested

theorem rebase_side (h : ∀ i e, q.to.app (a i e) = s.side d i e) :
    (s.rebase q).side d = a := by
  apply funext
  intro i
  apply funext
  intro e
  exact (congrArg q.inv.app (h i e).symm).trans (q.left _)

theorem rebase_attaches (k : StrictSegal (Support.thetaSystem n) H)
    (h : ∀ i e, q.to.app (a i e) = s.side d i e) : Attaches d a :=
  (s.rebase_side d q h) ▸ attaches (s.rebase q) d k

theorem rebase_comparison (k : StrictSegal (Support.thetaSystem n) H)
    (h : ∀ i e, q.to.app (a i e) = s.side d i e)
    {l : NatMap K H'} {t : I → H'.obj w} (v : Free d l t a) :
    ∃ r : SetIso H' H, l.seq r.to = q.to.seq s.inc ∧
      ∀ i, r.to.app (t i) = s.generator i := by
  have u := (s.rebase q).freeExtension d k
  rw [s.rebase_side d q h] at u
  exact (free_iff.mp v).comparison u

end NerveStep
end
end WeakUnits.Theta
