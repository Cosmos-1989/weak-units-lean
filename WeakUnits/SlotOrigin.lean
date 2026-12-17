module
public import WeakUnits.RemoveInitial

@[expose] public section

/-! # The fibre over the initial base has one slot with full support -/
namespace WeakUnits.Join
open CutMaps Cutting
variable {B I : Thin} {E : Type} (S : Slots E B) (R : E → E → Prop)

structure Slots.Origin (S : Slots E B) where
  point : B.Obj
  first : B.First point
  index : S.J point
  sole : ∀ i : S.J point, i = index
  full : ∀ x, S.occ point index x

namespace Slots

theorem fibre_finite (ev : Listed E) {b} (j : Listed (S.J b)) :
    FiniteOrder (S.fibre R b) := by
  refine ⟨fun p q a d => funext fun k => Levels.ext fun x => ⟨a k x,d k x⟩,?_⟩
  apply (j.prod ev.bits).subsets.embed (fun p x => (p x.1).has x.2)
  exact fun _ _ h => funext fun k => Levels.ext fun x => Iff.of_eq (congrFun h (k,x))

theorem bundle_finite (ev : Listed E) (h : FiniteOrder B) (j : ∀ b, Listed (S.J b)) :
    FiniteOrder (Family.bundle S R) := by
  constructor
  · rintro ⟨b,x⟩ ⟨c,y⟩ ⟨u,k⟩ ⟨v,l⟩
    obtain rfl := h.antisymm _ _ u v
    erw [(S.diagram R).unit] at k l
    exact congrArg (Sigma.mk b) ((S.fibre_finite R ev (j b)).antisymm _ _ k l)
  obtain ⟨L,u⟩ := h.finite
  let F := fun b => (S.fibre_finite R ev (j b)).finite
  refine ⟨L.flatMap fun b => (F b).choose.map (Sigma.mk b),?_⟩
  rintro ⟨b,x⟩
  exact List.mem_flatMap.mpr ⟨_,u b,List.mem_map.mpr ⟨_,(F b).choose_spec x,rfl⟩⟩

noncomputable def along (F : OrderIso I B.rest) : Slots E I where
  J i := S.J (F.to i).val
  occ i := S.occ (F.to i).val
  parent e := S.parent (F.forward.mono e)
  unit _ j := S.unit _ j
  mul e f := S.mul (F.forward.mono e) (F.forward.mono f)
  incl e := S.incl (F.forward.mono e)

variable {S}
namespace Origin
variable (o : S.Origin)

noncomputable def zero (o : S.Origin) (R : E → E → Prop) : (Family.bundle S R).Obj :=
  ⟨o.point,(S.diagram R).zero o.point⟩

theorem first_zero : (Family.bundle S R).First (o.zero R) := by
  rintro ⟨b,x⟩
  refine ⟨o.first _,?_⟩
  erw [S.strictZero R (o.first b)]
  exact (S.diagram R).least _ _

theorem onto_start (f : Face (Subdivision.ideals R)) (j : S.J o.point) :
    ∀ p, ((S.start R o.point).app f j).has p ↔ (Levels.whole f).has p := by
  have full (x) : S.occ o.point j x := by rw [o.sole j]; exact o.full x
  have e (p) : Levels.mask (S.occ o.point j) p = p := by
    funext x
    simp only [Levels.mask,ite_eq_left (full x)]
  intro p
  constructor
  · rintro ⟨_,q,h,rfl⟩
    rwa [e]
  intro g
  obtain ⟨⟨x,_,u⟩,⟨y,_,v⟩⟩ := (Levels.whole f).across g
  exact ⟨⟨⟨_,full x,u⟩,⟨_,full y,v⟩⟩,p,g,e p⟩

theorem start_iff (f g : Face (Subdivision.ideals R)) :
    (S.fibre R o.point).le ((S.start R o.point).app f) ((S.start R o.point).app g) ↔
      (flags (Subdivision.ideals R)).le f g := by
  refine ⟨?_,fun e => (S.start R _).mono e⟩
  intro e x t
  obtain ⟨_,a⟩ := (o.onto_start R g o.index x.val).mp
    (e _ _ ((o.onto_start R f o.index x.val).mpr ⟨x.property,t⟩))
  exact a

theorem start_nonzero (f : Face (Subdivision.ideals R)) :
    (S.start R o.point).app f ≠ (S.diagram R).zero o.point := by
  intro e
  obtain ⟨x,t⟩ := f.nonempty
  have g := (o.onto_start R f o.index x.val).mpr ⟨x.property,t⟩
  rw [e] at g
  exact g

end Origin
end Slots
end WeakUnits.Join
