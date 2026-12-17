module
public import WeakUnits.PointLabels

@[expose] public section

/-! # Free extension with prescribed sides and images of the top generators -/
namespace WeakUnits.Theta
open Site
namespace NerveStep
variable {n : Nat} {L H K : SetPre (theta n)} {I : Type} {z w : (theta n).Obj}
    (s : NerveStep L H I w) (d : GlobeFaces (Support.thetaSystem n) z w)
    {X : Pre (theta n)} {m : Nat}

noncomputable def generator (i : I) : H.obj w := (s.attachment.atCell i).sectionAt

theorem on_generator (i : I) (e : Bool) :
    H.res (d.face e) (s.generator i) = s.inc.app (s.side d i e) :=
  ((s.attachment.atCell i).yoneda _).trans
    (s.commutes i (d.face e) (((Support.thetaSystem n).proper_iff _).mpr (d.misses e))).symm

structure Fits (a : NatMap L K) (p : I → K.obj w) : Prop where
  face : ∀ i e, K.res (d.face e) (p i) = a.app (s.side d i e)

structure Extends (a : NatMap L K) (p : I → K.obj w) (b : NatMap H K) : Prop where
  lower : s.inc.seq b = a
  top : ∀ i, b.app (s.generator i) = p i

theorem glue {a : NatMap L K} {p : I → K.obj w} (h : s.Fits d a p) (i : I) :
    (s.boundary i).seq a = ((Support.thetaSystem n).proper w).embed.seq (yoneda K (p i)) := by
  apply NatMap.ext
  rintro x ⟨f,u⟩
  obtain ⟨e,g,rfl⟩ := d.cover f (((Support.thetaSystem n).proper_iff _).mp u)
  exact (congrArg a.app (s.on_side d i e g)).trans ((a.natural _ _).trans
    ((congrArg (K.res g) (h.face i e).symm).trans (K.comp g _ _)))

theorem extend (k : SegalFibrant (Support.thetaSystem n) X)
    {a : NatMap L (X.level m)} {p : I → (X.level m).obj w} (h : s.Fits d a p) :
    ∃ b : NatMap H (X.level m), s.Extends a p b := by
  obtain ⟨t,⟨u,v⟩,_⟩ := s.pushout a (fun i => yoneda _ (p i)) (s.glue d h)
  obtain ⟨b,e⟩ := extend_level (s.strong.2 k).1 t
  refine ⟨b,(congrArg s.base.seq e).trans u,fun i => ?_⟩
  have l := (congrArg (s.cell i).seq e).trans (v i)
  exact (congrArg NatMap.sectionAt l).trans ((X.level m).ident _)

theorem fits_iff (k : SegalFibrant (Support.thetaSystem n) X)
    (a : NatMap L (X.level m)) (p : I → (X.level m).obj w) :
    s.Fits d a p ↔ ∃ b : NatMap H (X.level m), s.Extends a p b := by
  refine ⟨s.extend d k,?_⟩
  rintro ⟨b,u⟩
  constructor
  intro i e
  rw [← u.top i,← b.natural,s.on_generator,← u.lower]
  rfl

end NerveStep
end WeakUnits.Theta
