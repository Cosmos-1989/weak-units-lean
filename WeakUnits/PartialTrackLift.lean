module
public import WeakUnits.StationaryLift
public import WeakUnits.TwoEndedTrack

@[expose] public section

/-! # Relative homotopy lifting from a prescribed end and a prescribed subfamily -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Track
variable {p : Map X Y}

theorem includeEnd (u : Below U V) (i : Fin 2) : Below ((line U).union (endAt V i)) (line V) :=
  fun t h => h.elim (u t.1) And.left

theorem lift (k : KanFibration p) (u : Below U V) (i : Fin 2)
    (a : PartialMap (line U) X) (b : PartialMap V X) (g : PartialMap (line V) Y)
    (matchAt : along a i = b.restr u)
    (left : a.post p = g.restr (mono u)) (start : b.post p = along g i) :
    ∃ r : PartialMap (line V) X, r.restr (mono u) = a ∧ along r i = b ∧ r.post p = g := by
  have e : a.EqualOn (edge b i) := by
    rintro n ⟨x,t⟩ l ⟨v,w⟩
    change t = const i n at w
    subst t
    exact val_eq matchAt _ l
  have eq : (a.glue (edge b i) e).post p = g.restr (includeEnd u i) := by
    apply PartialMap.ext
    rintro n ⟨x,t⟩ (h|⟨v,w⟩)
    · exact (congrArg p.app (a.first _ e (x,t) h)).trans (val_eq left _ h)
    change t = const i n at w
    subst t
    exact (congrArg p.app (a.second _ e (x,const i _) ⟨v,rfl⟩)).trans (val_eq start x v)
  obtain ⟨r,l,m⟩ := k (includeEnd u i) (either U V i) _ g eq
  exact ⟨r,PartialMap.ext fun x h => (val_eq l x (.inl h)).trans (a.first _ e _ h),
    PartialMap.ext fun x h => (val_eq l (x,const i _) (.inr ⟨h,rfl⟩)).trans
      (a.second _ e _ ⟨h,rfl⟩),m⟩

theorem at_face (a b : PartialMap V X) (x : K.obj n) (h : V.has x) :
    (faces a b).val (m := n) (x,const 0 n) (.inl ⟨h,rfl⟩) = a.val x h :=
  (edge a 0).first _ (face_agree a b) _ ⟨h,rfl⟩

theorem at_far (a b : PartialMap V X) (x : K.obj n) (h : V.has x) :
    (faces a b).val (m := n) (x,const 1 n) (.inr ⟨h,rfl⟩) = b.val x h :=
  (edge a 0).second _ (face_agree a b) _ ⟨h,rfl⟩

end Track
end WeakUnits.Pasting
