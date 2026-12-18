module
public import WeakUnits.PartialTrackLift

@[expose] public section

/-! # Lifting a vertical homotopy fixed at both ends along any Kan fibration -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Track
variable {p : Map X Y}

theorem lift_both (k : KanFibration p) (u : Below U V)
    (h : Vertical.Anodyne (inside U V)) (t : PartialMap (line U) X)
    (a b : PartialMap V X) (g : PartialMap (line V) Y)
    (l : along t 0 = a.restr u) (r : along t 1 = b.restr u)
    (old : t.post p = g.restr (mono u)) (start : a.post p = along g 0)
    (finish : b.post p = along g 1) :
    ∃ s : PartialMap (line V) X, s.restr (mono u) = t ∧ along s 0 = a ∧ along s 1 = b ∧
      s.post p = g := by
  have w : t.EqualOn (faces a b) := along_faces u t a b l r
  have e : (t.glue _ w).post p = g.restr (frame u) := by
    apply PartialMap.ext
    rintro n ⟨x,v⟩ (q|⟨q,d⟩|⟨q,d⟩)
    · exact (congrArg p.app (t.first _ w (x,v) q)).trans (val_eq old _ q)
    · change v = const 0 n at d
      subst v
      exact (congrArg p.app ((t.second _ w _ (.inl ⟨q,rfl⟩)).trans
        (at_face a b x q))).trans (val_eq start x q)
    · change v = const 1 n at d
      subst v
      exact (congrArg p.app ((t.second _ w _ (.inr ⟨q,rfl⟩)).trans
        (at_far a b x q))).trans (val_eq finish x q)
  obtain ⟨s,f,v⟩ := k (frame u) (anodyne h) _ g e
  exact ⟨s,PartialMap.ext fun x z => (val_eq f x (.inl z)).trans (t.first _ w x z),
    PartialMap.ext fun x z => (val_eq f (x,const 0 _) (.inr (.inl ⟨z,rfl⟩))).trans
      ((t.second _ w _ _).trans (at_face a b x z)),
    PartialMap.ext fun x z => (val_eq f (x,const 1 _) (.inr (.inr ⟨z,rfl⟩))).trans
      ((t.second _ w _ _).trans (at_far a b x z)),v⟩

end Track
end WeakUnits.Pasting
