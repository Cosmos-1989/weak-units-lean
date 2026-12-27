module
public import WeakUnits.PureThickening

@[expose] public section

/-! # The two natural faces of the thickened pure diagram and the common degeneracy -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Thicken
open Collapse.Wreath

open Outer.UnitPaths.Globe (cutLast)
variable {X : Pre (theta (n+1))} {Y : Pre (siteCat (n+1))} {m : Nat}

abbrev raised (Y : Pre (siteCat (n+1))) :=
  Augmented.presheaf ((Augmented.forget Y).pull (index n))

def depart (Y : Pre (siteCat (n+1))) (i : Bool) :
    Transform (raised Y) (Lower.restrict Y) := by
  refine Augmented.map ⟨fun x => Y.act (side i n x),?_⟩
  intro x y m f h t
  let a := Augmented.arr ((index n).map f) ((index n).keep h)
  let b := Augmented.arr ((Lower.included n).map f) ((Lower.included n).keep h)
  have eq : (siteCat (n+1)).mul (side i n x) a =
      (siteCat (n+1)).mul b (side i n y) :=
    Subtype.ext ((front i n).commute f).symm
  exact (Y.comp (side i n x) a t).trans
    ((congrArg (fun g => (Y.act g).app t) eq).trans (Y.comp b _ t).symm)

theorem coincide (Y : Pre (siteCat (n+1))) (x : (cat n).Obj) (h : (height n).low x.val) :
    (depart Y false).val (some x) = (depart Y true).val (some x) :=
  congrArg (fun f : (siteCat (n+1)).hom (some ((Lower.included n).obj x))
    (some ((index n).obj x)) => Y.act f) (Subtype.ext (low_faces n x.val h))

def insert (X : Pre (theta (n+1))) :
    Transform (restrictPure (cutLast X)) (raised (restrictPure X)) := by
  refine Augmented.map ⟨fun x => X.act ((shrink n).val x.val),?_⟩
  intro x y m f h t
  exact (X.comp ((shrink n).val x.val) ((Reduction.top n).i.map f) t).trans
    ((congrArg (fun g => (X.act g).app t) ((shrink n).commute f).symm).trans
      (X.comp ((raise n).map f) _ t).symm)

def compare (q : Presents X Y) : Transform (raised (restrictPure X)) (raised Y) :=
  Augmented.map ((Augmented.forgetMap q.compare).pull (index n))

abbrev degeneracy (q : Presents X Y) := (insert X).thenMap (compare q)

theorem shared (q : Presents X Y) (i) :
    (degeneracy q).thenMap (depart Y i) = q.lower.compare := by
  apply Transform.ext
  rintro (_|x) m t
  · cases t
  exact (q.compare.natural (side i n x) ((X.act ((shrink n).val x.val)).app t)).symm.trans
    (congrArg (q.compare.val (some ((Lower.included n).obj x))).app
      ((X.comp ((front i n).val x.val) ((shrink n).val x.val) t).trans
        ((congrArg (fun g => (X.act g).app t) (split i n _)).trans (X.ident t))))

end Thicken

end
end WeakUnits.Theta.Positive.PureSite
