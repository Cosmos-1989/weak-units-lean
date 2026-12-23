module
public import WeakUnits.IndexedRectification

@[expose] public section

/-! # Rectification recovers the original strict data on every prescribed face -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}

variable {L M N : Source J C} {T R S : Target J C} {K : Simp} {U V : Sub K}

namespace Family
open Bar.Incoming
variable (r : (pair M T).Family U)

theorem strict_coherent (d : Family M T U) :
    rectify d.coherent = d.post T.unit := by
  apply Family.ext
  intro a n t h
  apply Site.NatMap.ext
  intro x s
  apply Cone.ext
  intro m p u
  let q := p.post (dom a)
  have v := U.stable u h
  let z := ((d.val a).val (K.act u t) v).app s
  have eq : J.mul q.long p.last.arrow = p.first.arrow := p.long.property
  exact (congrArg ((T.res q.long).val x).app (d.natural p.last.arrow _ v s)).trans
    ((T.mul q.long p.last.arrow z).trans
      ((congrArg (fun f => ((T.res f).val x).app z) eq).trans
        (congrArg ((T.res p.first.arrow).val x).app
          (congrArg (fun f => Site.NatMap.app f s) ((d.val a).natural u t h)))))

theorem unresolve (d : Family M T U) (k : T.Splitting) :
    (rectify d.coherent).post k.map = d := by
  rw [strict_coherent]
  exact Family.ext fun _ _ _ _ => Site.NatMap.ext fun _ => k.retract _

theorem rectify_sub (v : Pasting.Below U V) {s : (pair M T).Family V}
    (h : ∀ {n} (p : Bar.String J n) t k, s.val p t (v t k) = r.val p t k) :
    (rectify s).sub v = rectify r := by
  apply Family.ext
  intro a n t g
  apply Site.NatMap.ext
  intro x l
  exact Cone.ext fun p u =>
    congrArg (fun f => Site.NatMap.app f ((M.res p.last.arrow).app l))
      (h (p.post (dom a)) _ (U.stable u g))

theorem rectify_pre (i : SourceMap L M) {s : (pair L T).Family U}
    (h : ∀ {n} (p : Bar.String J n) t k, ((restrict i T).on p).app (r.val p t k) = s.val p t k) :
    (rectify r).pre i = rectify s := by
  apply Family.ext
  intro a n t g
  apply Site.NatMap.ext
  intro x l
  apply Cone.ext
  intro m p u
  let d := (p.post (dom a))
  have v := U.stable u g
  exact (congrArg (r.val d (K.act u t) v).app (i.natural p.last.arrow l).symm).trans
    (congrArg (fun f => Site.NatMap.app f ((L.res p.last.arrow).app l)) (h d _ v))

end Family
end WeakUnits.Theta.Indexed
