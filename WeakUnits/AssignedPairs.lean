module
public import WeakUnits.AssignedFibres

@[expose] public section

/-! # The actual face maps of the component presheaf -/
namespace WeakUnits.Theta
open Site Collapse
variable {C : Cat} {S : Support C} {d : Height S} {x z w : C.Obj}
    {K : SetPre C} {X : Pre C}

theorem Height.lower_face (d : Height S) (a : Transform K.const X) (f : C.hom z w)
    (l : d.low z) (c : (d.fixed a).pi.obj w) :
    (d.fixed a).pi.res f c = (d.lower a).app
      (((d.base a w).descend c).val f (d.source f l)) := by
  obtain ⟨p,rfl⟩ := ((d.fixed a).obj w).quotient_onto 0 c
  let u : Label (d.sk w) K := Pair.right p
  have e : ((d.fixed a).act f).app p = ((d.lift a).val z).app (m := 0)
      (u.val f (d.source f l)) :=
    d.skeleton_one a l 0 (Label.ext fun g _ => u.natural g f (d.source f l))
  erw [(d.base a w).descend_eq p]
  exact ((d.fixed a).toPi.natural f p).symm.trans (congrArg ((d.fixed a).toPi.val z).app e)

theorem Rim.face_iff (r : Rim d z w) (a : Transform K.const X) (l : d.low z)
    (p : ParallelPair S z K) (c : (d.fixed a).pi.obj w) :
    r.sides a c = p ↔ ∀ e, (d.fixed a).pi.res (r.face e) c = (d.lower a).app (p.side e) := by
  constructor
  · intro h e
    exact (d.lower_face a _ l c).trans
      (congrArg (d.lower a).app (congrArg (fun v => ParallelPair.side v e) h))
  intro h
  exact ParallelPair.ext fun e => (d.lower_bij a l).1
    ((d.lower_face a (r.face e) l c).symm.trans (h e))

variable {n : Nat} {N : SetPre (theta n)} {T : Pre (theta (n+1))}

abbrev TopPair (N : SetPre (theta n)) :=
  ParallelPair (Support.thetaSystem n) (topGlobe n).obj N

namespace TopPair

noncomputable def raise (p : TopPair N) :
    ParallelPair (Support.thetaSystem (n+1)) ((Reduction.top n).i.obj (topGlobe n).obj)
      (N.pull (Reduction.top n).r) where
  side e := N.res ((Reduction.top n).counit _) (p.side e)
  agree := by
    intro x f k
    let H := Reduction.top n
    have t : (theta n).mul (H.r.map f) (H.counit _) = H.toLower f := by
      unfold Reduction.counit
      rw [← H.source,(theta _).right]
    exact (N.comp _ _ _).trans ((congrArg (fun u => N.res u _) t).trans
      ((p.agree _ (fun v => k ((GlobeFaces.lower_active n f).mp v))).trans
        ((congrArg (fun u => N.res u _) t.symm).trans (N.comp _ _ _).symm)))

noncomputable def labelled (p : TopPair N) (a : Transform N.const (T.pull (Reduction.top n).i)) :=
  (raise p).image ((Reduction.top n).extend a)

theorem labelled_side (p : TopPair N) (a : Transform N.const (T.pull (Reduction.top n).i)) (e) :
    (labelled p a).side e = (a.val _).app (m := 0) (p.side e) :=
  congrArg (fun v : Transform N.const (T.pull (Reduction.top n).i) =>
    ((Transform.val v (topGlobe n).obj).app (m := 0) (p.side e)))
    ((Reduction.top n).restrict_extend a)

def Cells (M : SetPre (theta (n+1))) (j : SetIso N (M.pull (Reduction.top n).i))
    (p : TopPair N) :=
  {c : M.obj (topGlobe (n+1)).obj // ∀ e, M.res ((topRim n).face e) c = j.to.app (p.side e)}

variable (a : Transform N.const (T.pull (Reduction.top n).i)) (p : TopPair N)

theorem face_iff (c : (assigned a).pi.obj (topGlobe (n+1)).obj) :
    (topRim n).sides (K := N.pull (Reduction.top n).r) ((Reduction.top n).extend a) c = raise p ↔
      ∀ e, (assigned a).pi.res ((topRim n).face e) c = (assignedLower a).to.app (p.side e) :=
  (topRim n).face_iff (K := N.pull (Reduction.top n).r) ((Reduction.top n).extend a)
    (Reduction.low_obj n _) (raise p) c

noncomputable def realize (t : ((topRim n).fibre T (labelled p a)).components) :
    Cells (assigned a).pi (assignedLower a) p :=
  let c := (topRim n).fromFibre (K := N.pull (Reduction.top n).r) ((Reduction.top n).extend a)
    (raise p) t
  ⟨c.val,(face_iff a p c.val).mp c.property⟩

theorem bijection : Function.Injective (realize a p) ∧ ∀ t, ∃ c, realize a p c = t := by
  have h := (topRim n).cells (K := N.pull (Reduction.top n).r) ((Reduction.top n).extend a) (raise p)
  constructor
  · intro c c' e
    have m := congrArg Subtype.val e
    exact h.1 (Subtype.ext m)
  intro t
  obtain ⟨c,e⟩ := h.2 ⟨t.val,(face_iff a p t.val).mpr t.property⟩
  have m := congrArg Subtype.val e
  exact ⟨c,Subtype.ext m⟩

end TopPair
end WeakUnits.Theta
