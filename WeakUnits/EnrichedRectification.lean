module
public import WeakUnits.EnrichedCoefficients

@[expose] public section

/-! # Strictification into the incoming resolution for space-valued sources -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow TrivialFibration HEquiv)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N T R S : Target J C}
namespace Enriched

open Bar.Incoming
variable (r : (pair M T).hoend.obj 0)

def value (p : Bar.String J n) (s : ((M.obj p.last).obj x).obj n) :
    ((T.obj p.first).obj x).obj n :=
  ((r.val p (Arrow.drop n) trivial).val x).app (s,Arrow.ident n)

theorem move (p : Bar.String J n) (v : Arrow m n) (s : ((M.obj p.last).obj x).obj n) :
    ((T.obj p.first).obj x).act v (value r p s) =
      ((T.res (p.front v)).val x).app
        (value r (p.res v) (((M.res (p.rear v)).val x).app (((M.obj p.last).obj x).act v s))) := by
  have l := r.natural v p (Arrow.drop n) trivial
  let z := ((M.obj p.last).obj x).act v s
  exact (((r.val p (Arrow.drop n) trivial).val x).natural v (s,Arrow.ident n)).symm.trans
    (congrArg (fun d : Transform ((M.obj p.last).tensor (Pasting.simplex m)) (T.obj p.first) =>
      (d.val x).app (z,Arrow.ident m)) l)

def cone (a : J.Obj) (s : ((M.obj a).obj x).obj n) :
    Cone (over (T.row x) a) (Pasting.simplex n) where
  val p u := value r (p.post (dom a))
    (((M.res p.last.arrow).val x).app (((M.obj a).obj x).act u s))
  natural := by
    intro k m v p u
    let z := ((M.obj a).obj x).act (v.comp u) s
    let q := p.post (dom a)
    refine (move r q v _).trans ?_
    apply congrArg ((T.res (q.front v)).val x).app
    apply congrArg (value r (q.res v))
    have g := ((M.res p.last.arrow).val x).natural v (((M.obj a).obj x).act u s)
    have l := ((M.obj a).obj x).comp v u s
    exact (congrArg ((M.res (q.rear v)).val x).app
      (g.symm.trans (congrArg ((M.res p.last.arrow).val x).app l))).trans
        ((M.mul (q.rear v) p.last.arrow z).trans
          (congrArg (fun i => ((M.res i).val x).app z) (p.rear v).property))

def rectify : Change M T.resolved where
  val a :=
    { val := fun x =>
        { app := cone r a
          natural := fun v s => Cone.ext fun p u => congrArg (value r (p.post (dom a)))
            (congrArg ((M.res p.last.arrow).val x).app (((M.obj a).obj x).comp u v s)) }
      natural := by
        intro x y n f s
        apply Cone.ext
        intro m p u
        have h := ((M.obj a).act f).natural u s
        have l := (M.res p.last.arrow).natural f (((M.obj a).obj y).act u s)
        exact (congrArg (value r (p.post (dom a)))
          ((congrArg ((M.res p.last.arrow).val x).app h.symm).trans l)).trans
            ((r.val (p.post (dom a)) (Arrow.drop m) trivial).natural f (_,Arrow.ident m)) }
  natural := by
    intro a b x n i s
    apply Cone.ext
    intro m p u
    exact congrArg (value r (p.post (dom a)))
      ((congrArg ((M.res p.last.arrow).val x).app (((M.res i).val x).natural u s).symm).trans
        (M.mul p.last.arrow i _))

end Enriched
end
end WeakUnits.Theta.Indexed
