module
public import WeakUnits.ColumnDetection
public import WeakUnits.MixedRecursion

@[expose] public section

variable {width : Nat}

/-! # Named vertices and columns of strict positive nerves -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
noncomputable section

open Theta.Positive Family
namespace Native.Labels
open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
open Outer.DK (sends onHomAt)
open Pasting (HEquiv)

variable {B C : Type} {n d : Nat} {S : Signature B d width} {T : Signature C d width}
    {a : B} {b : C} {A : Layer S} {A' : Layer T} {N : System A.next (site n)}
    {N' : System A'.next (site n)} {h : d < width}
    {D : FamilyOf (n := n+1) (extend h N)}
    {E : FamilyOf (n := n+1) (extend h N')}
open NamedColumn (V Column Chart)

def column (D : FamilyOf (n := n+1) (extend h N)) (x y : A.X a) :
    Column (D a) (String.point N x) (String.point N y) (down D (bd x y)) where
  edge t := Pasting.onDiscrete (String.bead (N := N) (x := t) (b := bd x y))
  src _ _ t := String.source h (N := N) (b := bd x y) t
  tgt _ _ t := String.target h (N := N) (b := bd x y) t
  natural g p _ t := (String.up h (N := N) (b := bd x y) t g p).symm
  marks _ _ q := q

theorem column_good (c : Correct D) (x y : A.X a) : (column D x y).Good := by
  let b := bd x y
  let q := column D x y
  have s : (insert (down D b)).seq (arrow (site n) (inclusion D b)) = q.inner :=
    inclusion_agrees D b
  have k := NamedColumn.complete (D a) (String.point N x) (String.point N y)
  exact (Realization.pointwise_iff _ k q.valid q.square).mpr
    ((Realization.pointwise_iff _ k q.valid s).mp (c b))

def chart (c : Correct D) (a : B) : Chart (D a) (String.point (a := a) N) where
  dense := dense (D a)
  space x y := N.space (bd x y)
  arrows x y := down D (bd x y)
  col := column D
  good := column_good c

def pairedChart (c : Correct D) (e : Correct E) (a : B) (b : C)
    (g : Selector.Compatible (D a) (E b))
    (k : ∀ x y v w, Selector.Compatible (down D (bd (a := a) x y)) (down E (bd (a := b) v w))) :=
  (chart c a).prod (chart e b) g k

theorem discrete_edges {R : Type} {S' : Signature R d width}
    {Z : Layer S'} {K : System Z.next (site n)} {F : FamilyOf (n := n+1) (extend h K)}
    {z : R} {u v : A.X a} {p q : A'.X b} {i j : Z.X z}
    {f : Marking.Hom (Assembly.pairMarks (D a) (E b)) (F z)}
    {g : Marking.Hom (Assembly.pairMarks (down D (bd u v)) (down E (bd p q)))
      (down F (bd i j))}
    (l : ∀ t (w : Cells.Hom (N.atShape t) u v) (r : Cells.Hom (N'.atShape t) p q),
      (f.map.val (susp t)).app (m := 0)
        (String.bead (N := N) (x := t) w,String.bead (N := N') (x := t) r) =
      String.bead (N := K) (x := t) (b := bd i j) ((g.map.val t).app (m := 0) (w,r))) :
    NamedColumn.Edges (NamedColumn.pair (column D u v) (column E p q)) (column F i j) f g := by
  rintro t m ⟨w,r⟩
  exact ((f.map.val (susp t)).natural (Pasting.Arrow.drop m)
    (String.bead (N := N) (x := t) (b := bd u v) w,String.bead (N := N') (x := t) (b := bd p q) r)).trans
    ((l t w r).trans (congrArg (String.bead (N := K) (x := t) (b := bd i j))
      ((g.map.val t).natural (Pasting.Arrow.drop m) (w,r)).symm))

end Native.Labels
end
end WeakUnits.Cells
