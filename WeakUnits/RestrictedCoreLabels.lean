module
public import WeakUnits.LowerProperParts

@[expose] public section

/-! # Partial core labellings descend along the split projections of the lower skeleton -/

namespace WeakUnits.Theta.Basis
open Site
noncomputable section
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
  {z : C.Obj} {A : Part (yo (C := C) z)} {M N : SetPre D}
  (b : Basis d H) (h : FullyFaithful H.i)

def onPart (q : Label (A.pull H.i) M) : Label (A.inter (d.sk z)) (M.pull H.r) where
  val f l := q.val _ (b.lands f l.1 l.2)
  natural := by
    intro x y u f l
    let v := H.r.map u
    have g := b.lands f l.1 l.2
    have j := b.lands (C.mul u f) (A.stable u l.1) ((d.sk z).stable u l.2)
    exact (q.congr j ((A.pull H.i).stable v g) (b.source u f _ l.2)).trans (q.natural v _ g)

def fromPart (b : Basis d H) (h : FullyFaithful H.i)
    (q : Label (A.inter (d.sk z)) (M.pull H.r)) : Label (A.pull H.i) M where
  val f l := M.res (Reduction.inverse h _) (q.val f ⟨l,d.source f (b.included _)⟩)
  natural := by
    intro x y u f l
    change M.res _ (q.val _ _) = M.res u (M.res _ (q.val _ _))
    erw [q.natural (H.i.map u) f ⟨l,d.source f (b.included _)⟩]
    change M.res _ (M.res _ _) = _
    erw [M.comp,M.comp,Reduction.inverse_natural]

theorem from_on (q : Label (A.pull H.i) M) :
    b.fromPart h (b.onPart q) = q := by
  apply Label.ext
  intro x f l
  have t := d.source f (b.included x)
  have j := (q.congr (b.lands f l t) ((A.pull H.i).stable (H.counit x) l)
    (b.low_descend f t)).trans (q.natural (H.counit x) f l)
  exact (congrArg (M.res (Reduction.inverse h x)) j).trans
    ((M.comp _ _ _).trans ((congrArg (fun m => M.res m _) (Reduction.counit_left h x)).trans
      (M.ident _)))

theorem on_from (q : Label (A.inter (d.sk z)) (M.pull H.r)) :
    b.onPart (b.fromPart h q) = q := by
  apply Label.ext
  intro x f l
  let g := b.descend f l.2
  have v : (A.inter (d.sk z)).has g := ⟨b.lands f l.1 l.2,d.source _ (b.included _)⟩
  have t : H.r.map (H.projection x) = Reduction.inverse h (H.r.obj x) := by
    calc
      _ = D.mul (H.r.map (H.projection x)) (D.unit _) := (D.right _).symm
      _ = _ := by rw [← Reduction.counit_right h (H.r.obj x), ← D.assoc,H.triangle_r,D.left]
  exact (congrArg (fun m => M.res m (q.val g v)) t.symm).trans
    ((q.natural (H.projection x) _ v).symm.trans (q.congr _ _ (b.spec f l.2)))

end
end WeakUnits.Theta.Basis
