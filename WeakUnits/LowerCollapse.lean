module
public import WeakUnits.BinaryFilling
public import WeakUnits.ConstantDiskFaces

@[expose] public section

/-! # Restricting a binary degeneracy to its positive lower faces -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Binary
open Pasting.Arc (atEnd Joins Rel)
abbrev IndexShape := Augmented.Shape (region 2)
abbrev place (C : IndexShape) : (siteCat 2).Obj := some C
variable {i : Fin 2} {C : IndexShape} {X : Pre (theta 2)} {Y : Pre (siteCat 2)}
    {m : Nat} {a b : (siteCat 2).Obj}

structure CollapseMap (i : Fin 2) (C : IndexShape) where
  arrow : (theta 2).hom (shape 2 i) C.val
  visible : ∀ {a : (theta 2).Obj} (f : (theta 2).hom a (shape 2 i)),
    (height 2).low a → (site 2).has f → (site 2).has ((theta 2).mul f arrow)

namespace CollapseMap
variable (D : CollapseMap i C)

def res (f : (siteCat 2).hom a (pos i)) (h : (basePart i).has f) :
    (siteCat 2).hom a (place C) := by
  cases a with
  | none => cases f
  | some x =>
    exact ⟨_,D.visible f.val ((skeleton f (real i)).mp h) f.property⟩

theorem commute (g : (siteCat 2).hom a b) (f : (siteCat 2).hom b (pos i))
    (h : (basePart i).has f) :
    D.res ((siteCat 2).mul g f) ((basePart i).stable g h) = (siteCat 2).mul g (D.res f h) := by
  cases b with
  | none => cases f
  | some b =>
    cases a with
    | none => cases g
    | some a => exact Subtype.ext ((theta 2).assoc _ _ D.arrow)

def mask (Y : Pre (siteCat 2)) : Map (Y.obj (place C)) (space (basePart i) Y) where
  app t := {
    val f h := (Y.act (D.res f h)).app t
    natural g f h := (congrArg (fun u => (Y.act u).app t) (D.commute g f h)).trans
      (Y.comp g (D.res f h) t).symm }
  natural u t := Site.Label.ext fun f h => (Y.act (D.res f h)).natural u t

def start (q : Presents X Y) : Map (X.obj C.val) (Y.obj (pos i)) :=
  (X.act D.arrow).thenMap (q.compare.val (pos i))

theorem boundary_start (q : Presents X Y) (t : (X.obj C.val).obj m) :
    (down i Y).app ((D.start q).app t) =
      (D.mask Y).app ((q.compare.val (place C)).app t) := by
  apply Site.Label.ext
  rintro (_|a) f h
  · cases f
  change (siteCat 2).hom (some a) (pos i) at f
  exact (q.compare.natural f ((X.act D.arrow).app t)).symm.trans
    ((congrArg (q.compare.val (some a)).app (X.comp f.val D.arrow t)).trans (q.compare.natural (D.res f h) t))

end CollapseMap

end Binary

end
end WeakUnits.Theta.Positive.PureSite
