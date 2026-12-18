module
public import WeakUnits.HomsInjective

@[expose] public section

/-! # The relative Segal extension test descends to every hom presheaf -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

open Pasting (PartialMap)

theorem good_hom (d : A.Good S.wreathSystem) (h : (domBase A).app a = (domBase A).app b) :
    Boundary.Good (Boundary.closed W (hom X a b)) S := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro x B k K U V i j p q _ _ _ e
  let u : PartialMap V A.ends :=
    ⟨fun _ _ => A.ends.constant (pairFor A h) _,
      fun w _ _ => (A.ends.constant_natural _ w).symm⟩
  obtain ⟨s,l,r,y⟩ := d.next.fill B k i j (p.post ((forget a b).val x))
    (q.post ((forget a b).power V)) u
    (PartialMap.ext fun t z => (pair_iff h _).mpr (p.val t z).property)
    (fun f w => PartialMap.ext fun t z => (pair_iff h _).mpr ((q.val f w).val t z).property)
    (Label.ext fun f w => PartialMap.ext fun t z =>
      congrArg Subtype.val (Pasting.val_eq (Label.at_eq e f w) t z))
  let v : PartialMap V ((hom X a b).obj x) :=
    ⟨fun t z => ⟨s.val t z,(pair_iff h _).mp (Pasting.val_eq r t z)⟩,
      fun w t z => Subtype.ext (s.natural w t z)⟩
  exact ⟨v,PartialMap.ext fun t z => Subtype.ext (Pasting.val_eq l t z),
    PartialMap.ext fun _ _ => rfl,Label.ext fun f w => PartialMap.ext fun t z =>
      Subtype.ext (Pasting.val_eq (Label.at_eq y f w) t z)⟩

theorem of_closed {T : Pre C} (d : Boundary.Good (Boundary.closed W T) S) :
    S.Segal T := by
  intro z
  refine ⟨top _,?_⟩
  intro K U V i p q e
  let b : PartialMap V (Pasting.discrete Unit) := ⟨fun _ _ => (),fun _ _ _ => rfl⟩
  have a : p.post (Site.test T i) = sections (power T U) (S.core z) q.point :=
    e.trans (congrArg (fun y => Label.restr y (top (S.core z))) q.full_label.symm)
  obtain ⟨t,l,_,r⟩ := d.fill _ (S.core_supported z) i (.inr (fun _ g => g)) q.point p b
    (PartialMap.ext fun _ _ => rfl) (fun _ _ => PartialMap.ext fun _ _ => rfl) a
  exact ⟨(yoneda (power T V) t).label,r,Label.ext fun f _ =>
    (congrArg ((power T U).res f) l).trans (q.repr f)⟩

theorem hom_segal (k : A.LiftsOver) (d : A.Good S.wreathSystem)
    (h : (domBase A).app a = (domBase A).app b) : SegalFibrant S (hom X a b) :=
  ⟨injective k d h,fun z => (exact_mapping _).mp (of_closed (good_hom d h) z)⟩
end Action
end
end Outer

end Positive
end WeakUnits.Theta
