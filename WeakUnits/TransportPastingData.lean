module
public import WeakUnits.PastingTowerTest

@[expose] public section

/-! # Parallelism, positivity and fullness under a change of strict models -/
namespace WeakUnits.Theta.GlobularTest
open Site
variable {C D : Cat} {S : Support C} {R : Support D}
    {w : Coordinates S R} {x : C.Obj}
    {v y u : D.Obj} {L H : SetPre D} {I : Type}
    {L' H' O : SetPre D} {l : NatMap O L} {l' : NatMap O L'}
    {m : NatMap L H} {m' : NatMap L' H'}
    {d : GlobeFaces R y u} {r : ThreeColumns w x}
theorem push_parallel (q : SetIso H H') {p : I → Bool → H.obj u} (a : Parallel d p) :
    Parallel d (fun i e => q.to.app (p i e)) := by
  intro i e
  exact (q.to.natural _ _).symm.trans
    ((congrArg q.to.app (a i e)).trans (q.to.natural _ _))

theorem push_positive (q : SetIso L L') (e : l.seq q.to = l')
    {p : I → Bool → L.obj u} (a : Positive d l p) :
    Positive d l' (fun i b => q.to.app (p i b)) := by
  subst l'
  refine ⟨push_parallel q a.1,?_⟩
  rintro i b ⟨v,h⟩
  exact a.2 i b ⟨v,(q.left _).symm.trans ((congrArg q.inv.app h).trans (q.left _))⟩

theorem push_full (q : SetIso L L') (v : SetIso H H')
    (a : l.seq q.to = l') (b : m.seq v.to = q.to.seq m')
    {p} (f : r.Full l m p) : r.Full l' m' (v.to.app p) := by
  subst l'
  have back {z} (t : L'.obj z) :
      m.app (q.inv.app t) = v.inv.app (m'.app t) := by
    have e : v.to.app (m.app (q.inv.app t)) = m'.app t :=
      (congrArg (fun d => NatMap.app d (q.inv.app t)) b).trans (congrArg m'.app (q.right t))
    exact (v.left _).symm.trans (congrArg v.inv.app e)
  constructor
  · rintro ⟨t,h⟩
    exact f.1 ⟨_,(back t).trans ((congrArg v.inv.app h).trans (v.left _))⟩
  intro u h t k
  have w := (v.inv.natural r.total u).symm.trans ((congrArg v.inv.app h).trans (v.left _))
  obtain ⟨z,j⟩ := f.2 _ w _ ((back t).trans
    ((congrArg v.inv.app k).trans (v.inv.natural _ _)))
  exact ⟨z,(congrArg q.to.app j).trans (q.right _)⟩

theorem push_admissible {d : GlobeFaces R y (w.form (columnRow x 1))}
    (q : SetIso L L') (v : SetIso H H')
    (a : l.seq q.to = l') (b : m.seq v.to = q.to.seq m')
    {p : I → Bool → H.obj (w.form (columnRow x 1))} (f : Admissible r d l m p) :
    Admissible r d l' m' (fun i e => v.to.app (p i e)) :=
  ⟨push_parallel v f.1,fun i e => push_full q v a b (f.2 i e)⟩

end WeakUnits.Theta.GlobularTest
