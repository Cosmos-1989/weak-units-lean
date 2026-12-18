module
public import WeakUnits.ExpansionValues

@[expose] public section

/-! # Unique lifts on the inert globes give a unique lift on an arbitrary shape -/
namespace WeakUnits.Theta
open Site
namespace Expansion
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

variable {K L : SetPre C} {p : NatMap K L} {f : C.hom x y} {r : K.obj x} {s : L.obj y}


variable {j : C.hom g y} {i : C.hom u x}
namespace Pieces
variable (d : Pieces S p f r s)


variable (c : ∀ {g} (j : C.hom g y), S.globe g → S.inert j → Connected S f j)
    (k : StrictSegal S K) (l : StrictSegal S L)
include k l c d

theorem glue : Lifts p f r s := by
  obtain ⟨b,h⟩ := (d.target c).build k
  have cover {u} (i : C.hom u x) (w : S.globe u) (a : S.inert i) :
      K.res (S.embed (C.mul i f)) b = d.part w a := by
    apply Core.eq k
    intro g j v t
    rw [K.comp]
    have m := S.inert_mul t (S.spec (C.mul i f)).2.1
    exact (h _ v m).trans (d.by_part c v m w a j rfl)
  have detect {b' : K.obj y}
      (e : ∀ {u} (i : C.hom u x) (w : S.globe u) (a : S.inert i),
        K.res (S.embed (C.mul i f)) b' = d.part w a)
      {g} (j : C.hom g y) (v : S.globe g) (t : S.inert j) (q : Occurs S f j) :
      K.res j b' = K.res q.covers.choose (d.part q.small q.inert) := by
    rw [← e q.cell q.small q.inert,K.comp,q.covers.choose_spec]
  refine ⟨b,⟨Core.eq k ?_,Core.eq l ?_⟩,?_⟩
  · intro u i w a
    rw [K.comp,← (S.spec (C.mul i f)).2.2,← K.comp,cover i w a,(d.fits w a).1]
  · intro g j v t
    obtain ⟨q⟩ := occurs c v t
    rw [← p.natural,detect cover j v t q,p.natural,(d.fits _ _).2,L.comp,q.covers.choose_spec]
  intro b' a
  have e {u} (i : C.hom u x) (w : S.globe u) (t : S.inert i) :
      K.res (S.embed (C.mul i f)) b' = d.part w t := by
    refine (d.atGlobe i w t).eq ?_ (d.fits w t)
    exact ⟨by rw [K.comp,(S.spec _).2.2,← K.comp,a.1],by rw [p.natural,a.2]⟩
  apply Core.eq k
  intro g j v t
  obtain ⟨q⟩ := occurs c v t
  exact (detect e j v t q).trans (detect cover j v t q).symm

end Pieces

theorem from_globes {n : Nat} {K L : SetPre (theta n)} {p : NatMap K L}
    {x} {r : K.obj x} (k : StrictSegal (Support.thetaSystem n) K)
    (l : StrictSegal (Support.thetaSystem n) L)
    (a : ∀ {g} (i : (theta n).hom g x), (Support.thetaSystem n).globe g →
      (Support.thetaSystem n).inert i → Cartesian (Support.thetaSystem n) p (K.res i r)) :
    Cartesian (Support.thetaSystem n) p r :=
  fun _ h _ e => (pieces e a).glue (fun _ g t => theta_connected n h g t) k l
end Expansion
end WeakUnits.Theta
