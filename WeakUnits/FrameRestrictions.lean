module
public import WeakUnits.FrameParameters

@[expose] public section

/-! # Relative lifting with values in a prescribed simplicial subspace -/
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

variable {D : Simp}
def Lands (E : Sub D) (a : PartialMap U D) : Prop :=
  ∀ {n} (t : L.obj n) (h : U.has t), E.has (a.val t h)

def codomain (E : Sub D) (a : PartialMap U D) (h : Lands E a) : PartialMap U E.toSimp :=
  ⟨fun t u => ⟨a.val t u,h t u⟩,fun v t u => Subtype.ext (a.natural v t u)⟩

variable {E : Sub D} {p : Map D M}
theorem box_filler (k : TrivialFibration (E.incl.thenMap p))
    (u : Pasting.Below A B) (i : Pasting.Below U V)
    (s : PartialMap (rect B U) D) (t : PartialMap (rect A V) D)
    (b : PartialMap (rect B V) M)
    (l : s.restr (west u U) = t.restr (south A i))
    (w : s.post p = b.restr (south B i)) (r : t.post p = b.restr (west u V))
    (f : Lands E s) (g : Lands E t) :
    ∃ q : PartialMap (rect B V) D,
      q.restr (south B i) = s ∧ q.restr (west u V) = t ∧ q.post p = b := by
  have e : s.EqualOn t := fun x h j => val_eq l x ⟨j.1,h.2⟩
  let d := s.glue t e
  have v : Lands E d := by
    rintro n x (h|h)
    · exact (s.first t e x h).symm ▸ f x h
    exact (s.second t e x h).symm ▸ g x h
  have a : Pasting.Below ((rect B U).union (rect A V)) (rect B V) :=
    fun x h => h.elim (south B i x) (west u V x)
  have m : (codomain E d v).post (E.incl.thenMap p) = b.restr a := by
    apply PartialMap.ext
    rintro n x (h|h)
    · exact (congrArg p.app (s.first t e x h)).trans (val_eq w x h)
    exact (congrArg p.app (s.second t e x h)).trans (val_eq r x h)
  obtain ⟨z,y,c⟩ := k a _ _ m
  exact ⟨z.post E.incl,PartialMap.ext fun x h =>
    (congrArg E.incl.app (val_eq y x (.inl h))).trans (s.first t e x h),
    PartialMap.ext fun x h =>
      (congrArg E.incl.app (val_eq y x (.inr h))).trans (s.second t e x h),c⟩

variable (a : Transform X Y) (u : Pasting.Below A B)

theorem joint_map {s t : PartialMap V ((object a u.embed).maps T)}
    (l : s.post ((side a u.embed).into T) = t.post ((side a u.embed).into T))
    (r : s.post ((edge a u.embed).into T) = t.post ((edge a u.embed).into T)) : s = t := by
  apply Pasting.PartialMap.ext
  intro n x h
  apply Transform.ext
  rintro z m ⟨⟨⟨v,y⟩,⟨j,e⟩|⟨j,e⟩⟩,o⟩
  · change (a.val z).app j = v at e
    subst v
    exact apply_eq (val_eq l x h) (x := z) (n := m) ((j,y),o)
  change u.embed.app j = y at e
  subst y
  exact apply_eq (val_eq r x h) (x := z) (n := m) ((v,j),o)

theorem relative (E : Sub (Y.maps T)) (k : TrivialFibration (E.incl.thenMap (a.into T)))
    (i : Pasting.Below U V)
    (s : PartialMap U ((Y.tensor B.toSimp).maps T)) (t : PartialMap V ((object a u.embed).maps T))
    (e : s.post ((incl a u.embed).into T) = t.restr i)
    (f : Lands E (total s))
    (g : Lands E (total (t.post ((edge a u.embed).into T)))) :
    ∃ q : PartialMap V ((Y.tensor B.toSimp).maps T), q.restr i = s ∧ q.post ((incl a u.embed).into T) = t := by
  let b := t.post ((side a u.embed).into T)
  let d := t.post ((edge a u.embed).into T)
  have w : s.post ((a.tensor B.toSimp).into T) = b.restr i :=
    congrArg (fun v => v.post ((side a u.embed).into T)) e
  have l : s.post ((Y.vary u.embed).into T) = d.restr i :=
    congrArg (fun v => v.post ((edge a u.embed).into T)) e
  obtain ⟨q,m,p,r⟩ := box_filler k u i (total s) (total d) (total b)
    (congrArg total l) (congrArg total w) rfl f g
  refine ⟨split q,total_inj ?_,joint_map a u (total_inj ?_) (total_inj ?_)⟩
  · rw [total_restr,total_split,m]
  · change total ((split q).post ((a.tensor B.toSimp).into T)) = total b
    rw [total_tensor,total_split,r]
  change total ((split q).post ((Y.vary u.embed).into T)) = total d
  rw [total_vary,total_split,p]

end Frame

end
end Entire
end Positive
end WeakUnits.Theta
