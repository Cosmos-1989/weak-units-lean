module
public import WeakUnits.ConeComponents
public import WeakUnits.YonedaLimit

@[expose] public section

/-! # The homotopy-coherent replacement fixes downward closed discrete levels -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Ran
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}

open Pasting (functions)
open Pasting.Functions (change)
variable {L : Space V} {s t u : D.Obj} {l : Nat}

open Pasting (SimpIso discrete Homotopy)
variable {I : Type}

theorem fixed_maps {A B : Simp} {a b : Map A B} (e : SimpIso B (discrete I))
    (H : Homotopy a b) (r : A.obj n) : a.app r = b.app r := by
  let h := H.post e.to
  have c (x : A.obj 0) : e.to.app (a.app x) = e.to.app (b.app x) := by
    have f (i : Fin 2) : h.run x (Pasting.Cylinder.const i 0) =
        h.run (A.constant x 1) (Arrow.ident 1) := by
      refine Eq.trans ?_ (h.natural (Arrow.pick i) (A.constant x 1) (Arrow.ident 1))
      exact congrArg (fun r => h.run r (Pasting.Cylinder.const i 0))
        (((A.constant_natural x (Arrow.pick i)).trans (A.constant_zero x)).symm)
    exact (h.start _).symm.trans ((f 0).trans ((f 1).symm.trans (h.finish _)))
  apply e.one n
  let u : Arrow 0 n := Arrow.pick 0
  exact ((a.thenMap e.to).natural u r).symm.trans ((c _).trans ((b.thenMap e.to).natural u r))

def discreteAt (P : Space W) (x : C.Obj) (I : Type)
    (d : ∀ a : (OverId W x).Obj, SimpIso (P.obj a.src) (discrete I)) :
    SimpIso ((replace P).obj x) (P.obj x) where
  to := atId P x
  inv := (eta P).val x
  right r := (P.ident _).trans ((P.obj x).ident r)
  left := by
    intro n t
    apply Bar.Cone.ext
    intro m p u
    let G := value (identical W) P x
    let v : Arrow 0 m := Arrow.pick 0
    let a := p.first
    have f : (G.eval a).app t =
        (P.act a.arrow a.pos).app ((atId P x).app t) :=
      fixed_maps (d a) (G.transfer ((terminal W x).val a)) t
    apply (d a).one m
    change (d a).to.app ((P.act a.arrow a.pos).app ((P.obj x).act u ((atId P x).app t))) =
      (d a).to.app (t.val p u)
    refine (congrArg (d a).to.app ((P.act a.arrow a.pos).natural u _)).trans ?_
    refine (congrArg (fun q => (d a).to.app ((P.obj a.src).act u q)) f.symm).trans ?_
    exact ((d a).to.natural u _).trans (((d a).to.natural (v.comp u) _).symm.trans
      ((congrArg (d a).to.app (Bar.Diagram.start_val t p u).symm).trans
        ((d a).to.natural v _)))

end Ran
end Positive
end WeakUnits.Theta
