module
public import WeakUnits.FrameRestrictions
public import WeakUnits.FibreBoundaries

@[expose] public section

/-! # Enriched boundary tests above a prescribed dimension -/

namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Entire
noncomputable section
open SmallObject

namespace Frame
open Pasting (PartialMap Sub val_eq)
variable {A B : Sub K} {U V : Sub L}

open Pasting.Skeleta (Higher Through on_boundary attachBoundary zero_fibres)

variable {D : Simp} {p : Map D M}

theorem rect_lift (k : Higher n p) (u : Pasting.Below A B) (j : Through n u)
    (i : Pasting.Below U V) (s : PartialMap (rect B U) D) (t : PartialMap (rect A V) D)
    (b : PartialMap (rect B V) M) (l : s.restr (west u U) = t.restr (south A i))
    (w : s.post p = b.restr (south B i)) (r : t.post p = b.restr (west u V)) :
    ∃ q : PartialMap (rect B V) D,
      q.restr (south B i) = s ∧ q.restr (west u V) = t ∧ q.post p = b := by
  have e : s.EqualOn t := fun x h g => val_eq l x ⟨g.1,h.2⟩
  have a : Pasting.Below ((rect B U).union (rect A V)) (rect B V) :=
    fun x h => h.elim (south B i x) (west u V x)
  have d : Through n a := fun h x v => .inr ⟨j h x.1 v.1,v.2⟩
  have m : (s.glue t e).post p = b.restr a := by
    apply PartialMap.ext
    rintro _ x (h|h)
    · exact (congrArg p.app (s.first t e x h)).trans (val_eq w x h)
    exact (congrArg p.app (s.second t e x h)).trans (val_eq r x h)
  obtain ⟨z,y,c⟩ := k.lifts (i := a) d _ _ m
  exact ⟨z,PartialMap.ext fun x h => (val_eq y x (.inl h)).trans (s.first t e x h),
    PartialMap.ext fun x h => (val_eq y x (.inr h)).trans (s.second t e x h),c⟩

variable (a : Transform X Y)

theorem higher (u : Pasting.Below A B) (k : Higher n (a.into T)) (j : Through n u) :
    TrivialFibration ((incl a u.embed).into T) := by
  intro L U V i s t e
  let b := t.post ((side a u.embed).into T)
  let d := t.post ((edge a u.embed).into T)
  have w : s.post ((a.tensor B.toSimp).into T) = b.restr i :=
    congrArg (fun v => v.post ((side a u.embed).into T)) e
  have l : s.post ((Y.vary u.embed).into T) = d.restr i :=
    congrArg (fun v => v.post ((edge a u.embed).into T)) e
  obtain ⟨q,m,p,r⟩ := rect_lift k u j i (total s) (total d) (total b)
    (congrArg total l) (congrArg total w) rfl
  refine ⟨split q,total_inj ?_,joint_map a u (total_inj ?_) (total_inj ?_)⟩
  · rw [total_restr,total_split,m]
  · change total ((split q).post ((a.tensor B.toSimp).into T)) = total b
    rw [total_tensor,total_split,r]
  change total ((split q).post ((Y.vary u.embed).into T)) = total d
  rw [total_vary,total_split,p]

theorem higher_valid (k : Higher n (a.into T)) (m : Nat) (d : n ≤ m) :
    TrivialFibration ((generator a m).inc.into T) :=
  higher a _ k (on_boundary n m d)

theorem higher_criterion (m : Mono a) (k : ∀ j, Extends (generator a (n+j)).inc T) :
    Higher n (a.into T) := by
  intro l h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  exact lifts a m _ (k j)

end Frame
end
end Entire
end Positive
end WeakUnits.Theta
