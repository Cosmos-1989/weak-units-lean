module
public import WeakUnits.IndexedStrings

@[expose] public section

/-! # Strict families in the slice resolution from homotopy-end data -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}

variable {L M N : Source J C} {T R S : Target J C} {K : Simp} {U V : Sub K}

namespace Family
open Bar.Incoming
variable (r : (pair M T).Family U)


theorem param (p : Bar.String J m) {v w : K.obj m}
    (h : U.has v) (k : U.has w) (e : v = w) : r.val p v h = r.val p w k := by
  subst w
  rfl

def cone (a : J.Obj) (t : K.obj n) (h : U.has t) (s : (M.obj a).obj x) :
    Cone (over (T.row x) a) (Pasting.simplex n) where
  val p u := (r.val (p.post (dom a)) (K.act u t) (U.stable u h)).app ((M.res p.last.arrow).app s)
  natural := by
    intro k m v p u
    let z := (M.res p.last.arrow).app s
    let q := p.post (dom a)
    have e := r.natural v q (K.act u t) (U.stable u h)
    have l := param r (q.res v) (U.stable v (U.stable u h)) (U.stable (v.comp u) h)
      (K.comp v u t)
    have j : (M.res (q.rear v)).app z = (M.res (p.res v).last.arrow).app s :=
      (M.mul _ _ s).trans (congrArg (fun f => (M.res f).app s) (p.rear v).property)
    exact (congrArg (fun d => Site.NatMap.app d z) e).trans
      (congrArg ((T.res (q.front v)).val x).app
        ((congrArg (fun d => Site.NatMap.app d ((M.res (q.rear v)).app z)) l).trans
          (congrArg (r.val (q.res v) (K.act (v.comp u) t) (U.stable (v.comp u) h)).app j)))

def strictAt (a : J.Obj) (t : K.obj n) (h : U.has t) :
    Site.NatMap (M.obj a) ((T.resolved.obj a).level n) where
  app := cone r a t h
  natural f s := Cone.ext fun p u =>
    (congrArg (r.val (p.post (dom a)) (K.act u t) (U.stable u h)).app
      ((M.res p.last.arrow).natural f s)).trans
        ((r.val (p.post (dom a)) (K.act u t) (U.stable u h)).natural f _)

def rectify : Family M T.resolved U where
  val a :=
    { val := strictAt r a
      natural := fun u t h => Site.NatMap.ext fun s => Cone.ext fun p v =>
        congrArg (fun d => Site.NatMap.app d ((M.res p.last.arrow).app s))
          (param r (p.post (dom a)) (U.stable v (U.stable u h)) (U.stable (v.comp u) h)
            (K.comp v u t)) }
  natural i t h s := Cone.ext fun p v =>
    congrArg (r.val (p.post (dom _)) (K.act v t) (U.stable v h)).app
      (M.mul p.last.arrow i s)

end Family
end WeakUnits.Theta.Indexed
