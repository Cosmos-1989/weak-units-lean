module
public import WeakUnits.RightKan

@[expose] public section

/-! # Labels in a coskeleton on an arbitrary sieve

A low support can have a high-dimensional domain. Descending such a map
before evaluating at the identity avoids a dimension assumption on the domain.
-/
namespace WeakUnits.Theta
open Site
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
    {x y z : C.Obj} {A B : Part (yo (C := C) z)} {K L : SetPre C}

namespace Height
variable (d : Height S)

noncomputable def expand (a : Label (A.inter (d.sk z)) K) : Label A (d.cosk K) where
  val f h :=
    { val := fun g k => a.val _ ⟨A.stable g h,d.target g f k⟩
      natural := fun u g _ => (a.congr _ _ (C.assoc u g f)).trans (a.natural u _ _) }
  natural f g _ := Label.ext fun u _ => a.congr _ _ (C.assoc u f g).symm

theorem expand_restr (a : Label A K) :
    d.expand (a.restr (A.fst (d.sk z))) = a.post (d.unitAt K) :=
  Label.ext fun f h => Label.ext fun g _ => a.natural g f h

theorem expand_map (a : Label (A.inter (d.sk z)) K) (p : NatMap K L) :
    d.expand (a.post p) =
      (d.expand a).post (⟨fun t => Label.post t p,fun _ _ => rfl⟩ : NatMap (d.cosk K) (d.cosk L)) :=
  rfl

end Height

namespace Basis
variable (b : Basis d H)
include b

theorem lands (f : C.hom y z) (h : A.has f) (k : (d.sk z).has f) :
    A.has (b.descend f k) := by
  obtain ⟨s,e⟩ := b.split y
  have t : C.mul s f = b.descend f k :=
    (congrArg (C.mul s) (b.spec f k).symm).trans
      ((C.assoc _ _ _).symm.trans ((congrArg (fun u => C.mul u _) e).trans (C.left _)))
  exact t ▸ (show A.has (C.mul s f) from A.stable s h)

omit b in
noncomputable def contract (b : Basis d H) (a : Label A (d.cosk K)) :
    Label (A.inter (d.sk z)) K where
  val f h := K.res (H.projection _) (Label.val (a.val _ (b.lands f h.1 h.2))
    (C.unit _) (d.source _ (b.included _)))
  natural := by
    intro x y u f h
    let v := H.i.map (H.r.map u)
    have g := b.lands f h.1 h.2
    have j := b.lands (C.mul u f) (A.stable u h.1) ((d.sk z).stable u h.2)
    have e := (a.congr j (A.stable v g) (b.source u f _ h.2)).trans (a.natural v _ g)
    have l := Label.at_eq e (C.unit _) (d.source _ (b.included _))
    let p : Label (d.sk _) K := a.val _ g
    have t := l.trans ((p.congr _ _ ((C.left v).trans (C.right v).symm)).trans
      (p.natural v _ (d.source (C.unit _) (b.included _))))
    exact (congrArg (K.res (H.projection x)) t).trans ((K.comp _ v _).trans
      ((congrArg (fun f => K.res f _) (H.projection_natural u).symm).trans (K.comp _ _ _).symm))

theorem contract_expand (a : Label (A.inter (d.sk z)) K) :
    b.contract (d.expand a) = a := by
  apply Label.ext
  intro y f h
  let g := b.descend f h.2
  have u : (A.inter (d.sk z)).has (C.mul (C.unit _) g) :=
    ⟨A.stable _ (b.lands f h.1 h.2),d.source _ (b.included _)⟩
  exact (a.natural (H.projection y) _ u).symm.trans (a.congr _ _
    ((congrArg (C.mul _) (C.left g)).trans (b.spec f h.2)))

theorem expand_contract (a : Label A (d.cosk K)) :
    d.expand (b.contract a) = a := by
  apply Label.ext
  intro y f h
  apply Label.ext
  intro x u k
  let v := b.descend u k
  have j := b.lands (C.mul u f) (A.stable u h) (d.target u f k)
  have e := (a.congr j (A.stable v h) (b.target u f _ k)).trans (a.natural v _ h)
  have l := Label.at_eq e (C.unit _) (d.source _ (b.included _))
  let p : Label (d.sk y) K := a.val f h
  have t := l.trans (p.congr _ (d.source _ (b.included _)) (C.left v))
  exact (congrArg (K.res (H.projection x)) t).trans
    ((p.natural (H.projection x) v _).symm.trans (p.congr _ _ (b.spec u k)))

theorem expand_inj : Function.Injective (d.expand (A := A) (K := K)) :=
  fun {p q} e => (b.contract_expand p).symm.trans
    ((congrArg b.contract e).trans (b.contract_expand q))

end Basis
end WeakUnits.Theta
