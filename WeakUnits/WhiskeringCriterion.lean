module
public import WeakUnits.WhiskeringFunctor

@[expose] public section

variable {width : Nat}

/-! # Detecting equivalences of both strict whiskering functors -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d width} {T : Signature C d width}
    {f : FaceMap S T} {a : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}
    {h : d < width} {e : A.Ends}
    {R H : (theta n).Obj}

namespace Arrays
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags)
open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
open Row (ord)
variable {g l m : Nat} {r s t : (theta n).Obj}
  {x y z : A.X a}

open Rect.Prolong.Tables (ProductCompatible)
open Assembly (stable)

open Theta.Positive.Selector

namespace AtOne
open PointModel OneMap
variable {L : Layer A.next} {K : Layer L.next} {j : d+1 < width}
  {F : FamilyOf (n := 2) (extend h (extend j (Native.constant K (site 0))))}
  {k : ProductCompatible (down (down F))}
  (u : LayerTest (n := 0) (down F) k) (w : Closed h (down F) a)
  (p : Cells.Hom L x x)


def leftFunctor (y : A.X a) : LocalMap (down F) (bd x y) (down F) (bd x y) := by
  let f := ((terminal j).before (down F (bd x y))).seq (leftAction (table h w) x y (name u p))
  refine OneMap.localMap f (leftObj (h := h) p) (leftArr (h := h) (atUnit u p)) ?_ ?_
  · intro q
    let z := (terminal j).atLevel (theta 1).pt 0
    refine (strict_left (t := (theta 1).pt) w (name u p) z (OneMap.node K q)).trans ?_
    erw [on_vertex u p z]
    exact String.ext (fun _ _ => rfl) (fun i => Fin.elim0 i)
  intro q t v
  let z := (terminal j).atLevel (susp (theta 0).pt) 0
  refine (strict_left (n := 1) (t := susp (theta 0).pt) w (name u p) z (OneMap.edge K v)).trans ?_
  erw [on_edge u p z]
  exact String.bead_mul (N := Native.constant K (site 0)) (x := (theta 0).pt)
    (high h x x y) (atUnit u p) v

theorem left_test (y : A.X a) :
    Pointwise (send (leftAction (table h w) x y (name u p))) ↔
      OneMap.DK (L := K) (K := K) j (leftObj (h := h) (y := y) p)
        (leftArr (h := h) (atUnit u p)) := by
  let v := down F (bd x y)
  let z := ((insert (J₁ j ())).val (theta 1).pt).app (m := 0) (pointObj (d := d+1))
  have e := (terminal j).point.drop_left z ((terminal j).left v)
  have g := SelectorZero.section_equiv ((terminal j).before v) (second (J₁ j ()) v) rfl e
  exact (SelectorZero.along _ _ g).trans
    (OneMap.criterion (leftFunctor u w p y) u.correct u.correct)


def rightFunctor (y : A.X a) : LocalMap (down F) (bd y x) (down F) (bd y x) := by
  let f := ((terminal j).after (down F (bd y x))).seq (rightAction (table h w) y x (name u p))
  refine OneMap.localMap f (rightObj (h := h) p) (rightArr (h := h) (atUnit u p)) ?_ ?_
  · intro q
    let z := (terminal j).atLevel (theta 1).pt 0
    refine (strict_right (t := (theta 1).pt) w (name u p) z (OneMap.node K q)).trans ?_
    erw [on_vertex u p z]
    exact String.ext (fun _ _ => rfl) (fun i => Fin.elim0 i)
  intro q t v
  let z := (terminal j).atLevel (susp (theta 0).pt) 0
  refine (strict_right (n := 1) (t := susp (theta 0).pt) w (name u p) z (OneMap.edge K v)).trans ?_
  erw [on_edge u p z]
  exact String.bead_mul (N := Native.constant K (site 0)) (x := (theta 0).pt)
    (high h y x x) v (atUnit u p)

theorem right_test (y : A.X a) :
    Pointwise (send (rightAction (table h w) y x (name u p))) ↔
      OneMap.DK (L := K) (K := K) j (rightObj (h := h) (y := y) p)
        (rightArr (h := h) (atUnit u p)) := by
  let v := down F (bd y x)
  let z := ((insert (J₁ j ())).val (theta 1).pt).app (m := 0) (pointObj (d := d+1))
  have e := (terminal j).point.drop_right z ((terminal j).right v)
  have g := SelectorZero.section_equiv ((terminal j).after v) (first v (J₁ j ())) rfl e
  exact (SelectorZero.along _ _ g).trans
    (OneMap.criterion (rightFunctor u w p y) u.correct u.correct)


end AtOne

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
