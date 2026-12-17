module
public import WeakUnits.SkeletonProjection

@[expose] public section

/-! # The lower skeleton represents labellings of the restricted Yoneda presheaf -/
namespace WeakUnits.Theta.Basis
open Site
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
    {x y z : C.Obj} {K : SetPre C} (b : Basis d H)

def down (q : Label (d.sk z) K) : NatMap ((yo z).pull H.i) (K.pull H.i) where
  app f := q.val _ (d.source f (b.included _))
  natural a f := q.natural (H.i.map a) f _

noncomputable def up (q : NatMap ((yo z).pull H.i) (K.pull H.i)) : Label (d.sk z) K where
  val f k := K.res (H.projection _) (q.app (b.descend f k))
  natural := by
    intro x y f g h
    change K.res (H.projection _) (q.app (b.descend (C.mul f g) _)) =
      K.res f (K.res (H.projection _) _)
    erw [b.source f g _ h,q.natural (H.r.map f)]
    change K.res _ (K.res (H.i.map _) _) = _
    erw [K.comp,K.comp,H.projection_natural]

theorem down_up (q : NatMap ((yo z).pull H.i) (K.pull H.i)) {x} (f : C.hom (H.i.obj x) z) :
    (b.down (b.up q)).app f = q.app f := by
  change K.res (H.projection _) (q.app (b.descend f _)) = _
  erw [b.low_descend,q.natural (H.counit x)]
  change K.res _ (K.res (H.i.map _) _) = _
  erw [K.comp,H.triangle_i,K.ident]

theorem up_down (q : Label (d.sk z) K) : b.up (b.down q) = q := by
  apply Label.ext
  intro x f h
  change K.res _ (q.val (b.descend f h) _) = _
  exact (q.natural (H.projection x) (b.descend f h) (d.source _ (b.included _))).symm.trans
    (q.congr _ _ (b.spec f h))

end WeakUnits.Theta.Basis
