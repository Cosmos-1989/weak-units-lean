module
public import WeakUnits.PathSpanEquivalence

@[expose] public section

/-! # Two-ended extension for the first path-span projection -/
namespace WeakUnits.Theta.Positive.CommonSpan
open Site SmallObject
open Pasting
open Direct.LabelPath (paths endAt)
noncomputable section
variable {C : Cat} {X Y Z T D : Pre C} {f : Transform X Z} {g : Transform Y Z}
variable (f g)

theorem kan_left (b : InjectiveFibrant Y) (c : InjectiveFibrant Z) (x : C.Obj) :
    KanFibration ((left f g).val x) := by
  intro K U V i w s a e
  let q := s.post (Fork.last (g.val x) (MappingPath.last (f.val x)))
  obtain ⟨d,k⟩ := Site.object_kan b x i w (s.post ((right f g).val x))
  obtain ⟨t,u,h,j⟩ := Track.extend_both (Site.object_kan c x) i w
    (PathObject.trace (q.post (MappingPath.route (f.val x)))) (a.post (f.val x)) (d.post (g.val x))
    ((MappingPath.start q).trans (congrArg (fun z => z.post (f.val x)) e))
    (PartialMap.ext fun y v => (s.val y v).meet.symm.trans (congrArg (g.val x).app (val_eq k y v).symm))
  have r : (MappingPath.join a t h).post (MappingPath.last (f.val x)) = d.post (g.val x) :=
    (congrArg (fun p => Track.along p 1) (PathObject.trace_pack t)).trans j
  have p := MappingPath.restrict_join a t h i q e.symm u
  exact ⟨Fork.make d (MappingPath.join a t h) r.symm,
    PartialMap.ext fun y v => Fork.Pair.ext (val_eq k y v) (val_eq p y v),rfl⟩

theorem trivial_left (a : InjectiveFibrant X) (b : InjectiveFibrant Y) (c : InjectiveFibrant Z)
    (e : ∀ x, HEquiv (f.val x)) (d : ∀ x, HEquiv (g.val x)) (x : C.Obj) :
    TrivialFibration ((left f g).val x) :=
  (KanFibration.trivial_iff (kan_left f g b c x)).mpr ((both f g a c e d).1 x)

end
end WeakUnits.Theta.Positive.CommonSpan
