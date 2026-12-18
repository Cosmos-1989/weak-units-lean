module
public import WeakUnits.ChosenLabelling

@[expose] public section

/-! # Compatibility of the extension on a nerve step with a map of its generators -/
namespace WeakUnits.Theta
open Site
namespace NerveStep
open Cellular
variable {n : Nat} {K L H K' L' H' : SetPre (theta n)} {I J J' : Type} {w z : (theta n).Obj}
    {s : NerveStep L H J w} {s' : NerveStep L' H' J' w}
    {d : GlobeFaces (Support.thetaSystem n) z w} {P : Shapes (theta n) I}
    {a : NatMap L K} {b : J → K.obj w} {a' : NatMap L' K'} {b' : J' → K'.obj w}
    {g : s.Fits d a b} {g' : s'.Fits d a' b'}
    {R : Layers s.domain P} {Q : Layers s'.domain P} {U : Fillers P K} {V : Fillers P K'}
    {f : NatMap H H'} {u : NatMap K K'}

theorem agree_domain {p q : NatMap H K} (e : s.inc.seq p = s.inc.seq q)
    (h : ∀ j, p.app (s.generator j) = q.app (s.generator j))
    {x} (t : H.obj x) (k : s.domain.has t) : p.app t = q.app t := by
  by_cases l : s.old.has t
  · let v := s.start.to.app (x := x) ⟨t,l⟩
    have w : s.inc.app v = t := congrArg Subtype.val (s.start.left _)
    exact (congrArg _ w.symm).trans ((congrArg (fun m => NatMap.app m v) e).trans (congrArg _ w))
  obtain ⟨i,r,rfl⟩ := s.attachment.cover t k l
  have z := (s.attachment.atCell i).yoneda r
  change H.res r (s.generator i) = _ at z
  erw [← z,p.natural,q.natural,h]

theorem chosen_map (g : s.Fits d a b) (g' : s'.Fits d a' b')
    (m : Maps R Q f) (v : Cellular.Preserves U V u)
    (j : NatMap L L') (w : J → J')
    (low : s.inc.seq f = j.seq s'.inc) (high : ∀ i, f.app (s.generator i) = s'.generator (w i))
    (sq : a.seq u = j.seq a') (top : ∀ i, u.app (b i) = b' (w i)) :
    (chosen g R U).seq u = f.seq (chosen g' Q V) := by
  have c := chosen_extends g R U
  have e := chosen_extends g' Q V
  have k : s.inc.seq ((chosen g R U).seq u) = s.inc.seq (f.seq (chosen g' Q V)) :=
    (congrArg (fun r => NatMap.seq r u) c.lower).trans (sq.trans
      ((congrArg j.seq e.lower.symm).trans (congrArg (fun r => NatMap.seq r (chosen g' Q V)) low.symm)))
  have t (i) : ((chosen g R U).seq u).app (s.generator i) =
      (f.seq (chosen g' Q V)).app (s.generator i) := by
    change u.app ((chosen g R U).app _) = (chosen g' Q V).app (f.app _)
    rw [c.top,top,high,e.top]
  refine m.extend v ?_
  intro x s h
  exact (congrArg u.app (R.boundary U (firstLabel g).onPart s h).symm).trans
    ((agree_domain (s := _) k t s h).trans (Q.boundary V (firstLabel g').onPart _ (m.old _ h)))
end NerveStep
end WeakUnits.Theta
