module
public import WeakUnits.IndexedLabels

@[expose] public section

/-! # The local extension problem at the composite of a string -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}

variable {L M N : Source J C} {T R S : Target J C} {K : Simp} {U V : Sub K}

namespace Family
variable (d : Family M T U)

def across (i : J.Hom a b) : PartialMap U (labels (M.obj b) (T.obj a)) :=
  ⟨fun {n} t h => ((d.val b).val t h).seq ((T.res i).level n),
    fun v t h => Site.NatMap.ext fun s =>
      (congrArg ((T.res i).val _).app
        (congrArg (fun r => Site.NatMap.app r s) ((d.val b).natural v t h))).trans
          (((T.res i).val _).natural v _)⟩

theorem cut (p : Bar.String J n) (u : Arrow m n) (t : K.obj k) (h : U.has t) :
    ((pair M T).move p u).app ((d.across (p.res u).long).val t h) =
      (d.across p.long).val t h := by
  apply Site.NatMap.ext
  intro x s
  let z := ((d.val p.last).val t h).app s
  refine (congrArg ((T.res (p.front u)).val x).app
    (congrArg ((T.res (p.res u).long).val x).app (d.natural (p.rear u) t h s))).trans ?_
  exact (congrArg ((T.res (p.front u)).val x).app (T.mul _ _ z)).trans
    ((T.mul _ _ z).trans (congrArg (fun i => ((T.res i).val x).app z) (p.cut u)))

def coherent : (pair M T).Family U where
  val p t h := (d.across p.long).val t h
  natural u p t h :=
    ((d.across p.long).natural u t h).symm.trans
      (d.cut p u (K.act u t) (U.stable u h)).symm

def constant (i : J.Hom a b) (n : Nat) :
    PartialMap (Bifunctor.inner U n) (labels (M.obj b) (T.obj a)) :=
  ⟨fun t h => (d.across i).val t.2 h,fun v t h => (d.across i).natural v t.2 h⟩

theorem provided (p : Bar.String J n) :
    Bifunctor.Square.provided d.coherent p = d.constant p.long n :=
  PartialMap.ext fun t h => d.cut p t.1 t.2 h

end Family
end WeakUnits.Theta.Indexed
