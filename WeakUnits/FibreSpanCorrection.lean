module
public import WeakUnits.RelativeOrbits

@[expose] public section

/-! # Relative correction along a span of trivial fibrations -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}
variable {D : Sub B} {u : Map D.toSimp C} {p : Map X C} {q : Map Y B}
open PathObject MappingPath
open Fillers (inc)
variable {U R : Sub T}
namespace Span
variable {s : Map Z (Fork.obj u p)} (c : Contraction s)
  (t : Map Z (Fork.obj D.incl q))
  (e : ∀ {n} (z : Z.obj n), (s.app z).fst = (t.app z).fst)

def output := t.thenMap (Fork.last D.incl q)

include e in
theorem over (z : Z.obj n) : (s.app z).fst.val = q.app ((output t).app z) :=
  (congrArg Subtype.val (e z)).trans (t.app z).meet

def link (e : ∀ {n} (z : Z.obj n), (s.app z).fst = (t.app z).fst) : Linking D u p q where
  send := c.sectionMap.thenMap (output t)
  over z := (congrArg (fun w : Fork.Pair u p _ => w.fst.val) (c.right z)).symm.trans
    (over t e _)

include e in
theorem stationary (z : Z.obj n) :
    (paths q).app ((paths (output t)).app ((Orbit.curve c).app z)) =
      (steady B).app (q.app ((output t).app z)) := by
  apply Map.ext
  intro m a
  refine (over t e _).symm.trans ?_
  exact (congrArg (fun w : Fork.Pair u p m => w.fst.val)
    ((c.over (Z.act a.2 z) a.1).trans (s.natural a.2 z))).trans
      (congrArg (B.act a.2) (over t e z))

theorem correction (k : TrivialFibration t) : (link c t e).Corrects := by
  intro T U R j a d y b f m
  have r : (a.post c.sectionMap).post t = (Fork.make d y f).restr j := by
    apply PartialMap.ext
    intro n x l
    exact Fork.Pair.ext ((e _).symm.trans
      ((congrArg Fork.Pair.fst (c.right (a.val x l))).trans (val_eq b x l))) (val_eq m x l)
  obtain ⟨w,l,h⟩ := k j _ _ r
  have out : w.post (output t) = y :=
    PartialMap.ext fun x g => congrArg Fork.Pair.snd (val_eq h x g)
  refine ⟨w.post s,PartialMap.ext ?_,PartialMap.ext ?_,
    (w.post (Orbit.curve c)).post (paths (output t)),PartialMap.ext ?_,PartialMap.ext ?_,
    PartialMap.ext ?_,PartialMap.ext ?_⟩
  · exact fun x g => (congrArg s.app (val_eq l x g)).trans (c.right _)
  · exact fun x g => (e _).trans (congrArg Fork.Pair.fst (val_eq h x g))
  · exact fun x g => congrArg (output t).app (Orbit.start c (w.val x g))
  · exact fun x g => (congrArg (output t).app (Orbit.finish c (w.val x g))).trans (val_eq out x g)
  · exact fun x g => (stationary c t e (w.val x g)).trans
      (congrArg (steady B).app (congrArg q.app (val_eq out x g)))
  intro n x g
  have v : (Orbit.curve c).app (w.val x (j x g)) = (steady Z).app (w.val x (j x g)) := by
    rw [show w.val x (j x g) = c.sectionMap.app (a.val x g) from val_eq l x g]
    exact Orbit.fixed c _
  exact (congrArg (paths (output t)).app v).trans
    ((steady_over _ _).trans (congrArg (steady Y).app (val_eq out _ _)))

end Span
end
end WeakUnits.Pasting.Horn.Classifier
