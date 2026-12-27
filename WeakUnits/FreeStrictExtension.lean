module
public import WeakUnits.FreeSubstitution
public import WeakUnits.StrictSegalRaise

@[expose] public section

/-! # Free strict extensions determined by their two faces -/
namespace WeakUnits.Theta
open Site
noncomputable section
variable {n : Nat} {L H H' K : SetPre (theta n)} {I : Type} {z w : (theta n).Obj}
/-- Universal property of a free strict extension in dimension at most n.
The test involves only the two specified faces, the lower nerve and the
images of the generators. -/
structure FreeExtension (d : GlobeFaces (Support.thetaSystem n) z w)
    (l : NatMap L H) (t : I → H.obj w) (a : I → Bool → L.obj z) : Prop where
  strict : StrictSegal (Support.thetaSystem n) H
  sides : ∀ i e, H.res (d.face e) (t i) = l.app (a i e)
  universal : ∀ {M : SetPre (theta n)}, StrictSegal (Support.thetaSystem n) M →
    ∀ (p : NatMap L M) (b : I → M.obj w), (∀ i e, M.res (d.face e) (b i) = p.app (a i e)) →
    ∃ q : NatMap H M, l.seq q = p ∧ (∀ i, q.app (t i) = b i) ∧
      ∀ r : NatMap H M, l.seq r = p → (∀ i, r.app (t i) = b i) → r = q

theorem NerveStep.freeExtension (s : NerveStep L H I w)
    (d : GlobeFaces (Support.thetaSystem n) z w)
    (k : StrictSegal (Support.thetaSystem n) H) :
    FreeExtension d s.inc s.generator (s.side d) := by
  refine ⟨k,s.on_generator d,?_⟩
  intro M m p b h
  obtain ⟨q,u⟩ := s.free_extend (s.free m) (d := d) (a := p) (b := b) ⟨h⟩
  exact ⟨q,u.lower,u.top,fun _ f g =>
    s.free_ext (s.free m) (f.trans u.lower.symm) (fun i => (g i).trans (u.top i).symm)⟩

namespace FreeExtension
variable {d : GlobeFaces (Support.thetaSystem n) z w}
    {l : NatMap L H} {t : I → H.obj w} {a : I → Bool → L.obj z}
    {l' : NatMap L H'} {t' : I → H'.obj w}
    (u : FreeExtension d l t a) (v : FreeExtension d l' t' a)

include u in
theorem ext (k : StrictSegal (Support.thetaSystem n) K)
    {q r : NatMap H K} (e : l.seq q = l.seq r) (h : ∀ i, q.app (t i) = r.app (t i)) :
    q = r := by
  obtain ⟨p,_,_,one⟩ := u.universal k (l.seq r) (fun i => r.app (t i))
    (fun i j => (r.natural _ _).symm.trans (congrArg r.app (u.sides i j)))
  exact (one q e h).trans (one r rfl (fun _ => rfl)).symm

include u v in
theorem comparison :
    ∃ e : SetIso H H', l.seq e.to = l' ∧ ∀ i, e.to.app (t i) = t' i := by
  obtain ⟨p,f,g,_⟩ := u.universal v.strict l' t' v.sides
  obtain ⟨q,h,k,_⟩ := v.universal u.strict l t u.sides
  have pq : p.seq q = (SetIso.refl H).to :=
    u.ext u.strict ((congrArg (fun m => NatMap.seq m q) f).trans h)
      (fun i => (congrArg q.app (g i)).trans (k i))
  have qp : q.seq p = (SetIso.refl H').to :=
    v.ext v.strict ((congrArg (fun m => NatMap.seq m p) h).trans f)
      (fun i => (congrArg p.app (k i)).trans (g i))
  exact ⟨⟨p,q,fun x => congrArg (fun m => NatMap.app m x) pq,
    fun x => congrArg (fun m => NatMap.app m x) qp⟩,f,g⟩

end FreeExtension

end
end WeakUnits.Theta
