module
public import WeakUnits.LowerCollapse

@[expose] public section

/-! # The boundary and evaluation of a globe retained by a degeneracy -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Binary
open Pasting.Arc (atEnd Joins Rel)
variable {i : Fin 2} {C : IndexShape} {X : Pre (theta 2)} {Y : Pre (siteCat 2)}
    {m : Nat} {a b : (siteCat 2).Obj}

namespace CollapseMap
variable (D : CollapseMap i C)

variable (s : (siteCat 2).hom (peak 2) (pos i))
    (t : (siteCat 2).hom (peak 2) (place C))

def Kept := (theta 2).mul s.val D.arrow = t.val

abbrev slot (Y : Pre (siteCat 2)) :=
  (D.mask Y).thenMap (along i Y s)

theorem maps_start (q : Presents X Y) (x : (X.obj C.val).obj m) :
    (Y.act s).app ((D.start q).app x) =
      (q.compare.val (peak 2)).app ((X.act ((theta 2).mul s.val D.arrow)).app x) :=
  (q.compare.natural s ((X.act D.arrow).app x)).symm.trans
    (congrArg (q.compare.val (peak 2)).app (X.comp s.val D.arrow x))

theorem kept_start (k : D.Kept s t) (q : Presents X Y) (x : (X.obj C.val).obj m) :
    (Y.act s).app ((D.start q).app x) =
      (Y.act t).app ((q.compare.val (place C)).app x) :=
  (D.maps_start s q x).trans ((congrArg (fun f => (q.compare.val (peak 2)).app
    ((X.act f).app x)) k).trans (q.compare.natural t x))

theorem kept_mask (k : D.Kept s t) (u : (Y.obj (place C)).obj m) :
    (D.slot s Y).app u = (border (n := 2) Y).app ((Y.act t).app u) := by
  apply Site.Label.ext
  rintro (_|a) f h
  · cases f
  change (siteCat 2).hom (some a) (peak 2) at f
  refine Eq.trans ?_ (Y.comp f t u).symm
  apply congrArg (fun p : (siteCat 2).hom (some a) (place C) => (Y.act p).app u)
  exact Subtype.ext (((theta 2).assoc f.val s.val D.arrow).trans
    (congrArg ((theta 2).mul f.val) k))

theorem kept_compare (k : D.Kept s t) (q : Presents X Y) (x : (X.obj C.val).obj 0)
    (u : (Y.obj (place C)).obj 1) (e : atEnd u 0 = (q.compare.val (place C)).app x)
    {w : (Y.obj (pos i)).obj 0} (v : (Y.act s).app w = (Y.act t).app (atEnd u 1)) :
    compares i ((D.mask Y).app u) ((D.start q).app x) w s :=
  ⟨(Y.act t).app u,(Pasting.Arc.natural _ _ _).symm.trans
    ((congrArg (Y.act t).app e).trans (D.kept_start s t k q x).symm),
    (Pasting.Arc.natural _ _ _).symm.trans v.symm,(D.kept_mask s t k u).symm⟩

end CollapseMap

end Binary

end
end WeakUnits.Theta.Positive.PureSite
