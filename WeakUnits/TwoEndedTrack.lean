module
public import WeakUnits.TrackBox

@[expose] public section

/-! # Extending a prescribed path between two maps along a vertical trivial inclusion -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Track

theorem disjoint (n) : const 0 n ≠ const 1 n :=
  fun h => Nat.zero_ne_one (congrArg Arrow.first h)

theorem face_agree (a b : PartialMap V X) :
    (edge a 0).EqualOn (edge b 1) :=
  fun _ h k => (disjoint _ (h.2.symm.trans k.2)).elim

noncomputable def faces (a b : PartialMap V X) :=
  (edge a 0).glue (edge b 1) (face_agree a b)

theorem along_faces (u : Below U V) (p : PartialMap (line U) X)
    (a b : PartialMap V X) (l : along p 0 = a.restr u) (r : along p 1 = b.restr u) :
    p.EqualOn (faces a b) := by
  rintro n ⟨x,t⟩ h (q|q)
  · have w : t = const 0 n := q.2
    subst t
    exact (val_eq l _ h).trans ((edge a 0).first _ (face_agree a b) _ q).symm
  have w : t = const 1 n := q.2
  subst t
  exact (val_eq r _ h).trans ((edge a 0).second _ (face_agree a b) _ q).symm

theorem extend_both (k : KanObject X) (u : Below U V)
    (h : Vertical.Anodyne (inside U V)) (p : PartialMap (line U) X)
    (a b : PartialMap V X) (l : along p 0 = a.restr u) (r : along p 1 = b.restr u) :
    ∃ s : PartialMap (line V) X, s.restr (mono u) = p ∧ along s 0 = a ∧ along s 1 = b := by
  have w : p.EqualOn (faces a b) := along_faces u p a b l r
  obtain ⟨s,e⟩ := k (frame u) (anodyne h) (p.glue _ w)
  refine ⟨s,PartialMap.ext fun t g => (val_eq e t (.inl g)).trans (p.first _ w t g),?_,?_⟩
  · apply PartialMap.ext
    intro n x v
    have z : (endAt V 0).has (m := n) (x,const 0 n) := ⟨v,rfl⟩
    exact (val_eq e _ (.inr (.inl z))).trans ((p.second _ w _ (.inl z)).trans
      ((edge a 0).first _ (face_agree a b) _ z))
  apply PartialMap.ext
  intro n x v
  have z : (endAt V 1).has (m := n) (x,const 1 n) := ⟨v,rfl⟩
  exact (val_eq e _ (.inr (.inr z))).trans ((p.second _ w _ (.inr z)).trans
    ((edge a 0).second _ (face_agree a b) _ z))

end Track
end WeakUnits.Pasting
