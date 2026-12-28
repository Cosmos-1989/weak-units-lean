module
public import WeakUnits.RestrictedCoreLabels

@[expose] public section

/-! # Transport of the strict and simplicial extension tests on arbitrary restricted subobjects -/

namespace WeakUnits.Theta.Basis
open Site
noncomputable section
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
  {z : C.Obj} {A : Part (yo (C := C) z)} {M N : SetPre D}
  (b : Basis d H) (h : FullyFaithful H.i)

variable {B : Part (yo (C := C) z)}
include b h

theorem lower_lifts (a : Below A B)
    (i : Below (A.inter (d.sk z)) (B.inter (d.sk z))) {p : NatMap N M} :
    Lifts p (a.pull H.i) ↔ Lifts (p.pull H.r) i := by
  constructor
  · intro w g f e
    obtain ⟨t,l,r⟩ := w (b.fromPart h g) (b.fromPart h f) (by
      refine (Label.ext fun _ _ => ?_).trans (congrArg (b.fromPart h) e)
      exact p.natural (Reduction.inverse h _) _)
    exact ⟨b.onPart t,(congrArg b.onPart l).trans (b.on_from h g),
      (congrArg b.onPart r).trans (b.on_from h f)⟩
  intro w g f e
  obtain ⟨t,l,r⟩ := w (b.onPart g) (b.onPart f) (congrArg b.onPart e)
  refine ⟨b.fromPart h t,(congrArg (b.fromPart h) l).trans (b.from_on h g),?_⟩
  refine (Label.ext fun _ _ => ?_).trans ((congrArg (b.fromPart h) r).trans (b.from_on h f))
  exact p.natural (Reduction.inverse h _) _

theorem lower_unique (a : Below A B)
    (k : UniqueOn (M.pull H.r) (A.inter (d.sk z)) (B.inter (d.sk z))) :
    UniqueOn M (A.pull H.i) (B.pull H.i) := by
  refine ⟨a.pull H.i,?_,?_⟩
  · intro g
    obtain ⟨q,w⟩ := k.onto (b.onPart g)
    exact ⟨b.fromPart h q,(congrArg (b.fromPart h) w).trans (b.from_on h g)⟩
  intro g f e
  have t := k.one (b.onPart g) (b.onPart f) (congrArg b.onPart e)
  exact (b.from_on h g).symm.trans ((congrArg (b.fromPart h) t).trans (b.from_on h f))

theorem lower_tests (a : Below A B) {T : Pre D} :
    Exact T (A.pull H.i) (B.pull H.i) ↔
      Exact (T.pull H.r) (A.inter (d.sk z)) (B.inter (d.sk z)) := by
  have i : Below (A.inter (d.sk z)) (B.inter (d.sk z)) := fun f l => ⟨a f l.1,l.2⟩
  exact ⟨fun t => ⟨i,fun u => (b.lower_lifts h a i).mp (t.choose_spec u)⟩,
    fun t => ⟨a.pull H.i,fun u => (b.lower_lifts h a i).mpr (t.choose_spec u)⟩⟩

omit b h in
theorem whole_part (d : Height S) (z : C.Obj) :
    (full _).inter (d.sk z) = d.sk z := Part.ext fun _ => and_iff_right trivial

end
end WeakUnits.Theta.Basis
