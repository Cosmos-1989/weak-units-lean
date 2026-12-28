module
public import WeakUnits.SplitPairBoundary
public import WeakUnits.PairLabels

@[expose] public section

/-! # Object and hom formulas for the paired label at every boundary -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n w : Nat}
    {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}

open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal ob)
open Outer.Action (hom)
open Rect.Multi (Top)
open Labels (point inner room)
open Labels.Joint (individual)
open Recognition (Covers)
open Pasting (HEquiv)
open Assembly (binary_complete)

variable {h : d < w} {A : Layer S} {L : Layer T}
    {U : Tower w A.next n} {V : Tower w L.next n}
    {Y : B → Pre (theta (n+1))} {Z : C → Pre (theta (n+1))}
    (f : FaceMap R S) (g : FaceMap R T)
    (s : Recognition.Family (.step h A U) Y) (t : Recognition.Family (.step h L V) Z)

theorem pair_point {a : D} (x : (pair f g A L).X a) :
    point (label f g s t a) x = (point (s (f.map a)) x.1,point (t (g.map a)) x.2) :=
  Prod.ext (Strict.pre_point (m := first f g A L) (product (first f g A L).next (second f g A L).next U V).fst s x)
    (Strict.pre_point (m := second f g A L) (product (first f g A L).next (second f g A L).next U V).snd t x)

theorem hits (r : Labels.Joint.Dense s) (v : Labels.Joint.Dense t) :
    Labels.Joint.Dense (label f g s t) := by
  rintro a ⟨u,z⟩
  obtain ⟨x,e⟩ := r (f.map a) u
  obtain ⟨y,b⟩ := v (g.map a) z
  refine ⟨(x,y),?_⟩
  erw [pair_point f g s t (a := a) (x,y)]
  exact pair_cls.mpr ⟨e,b⟩

abbrev splitLabel (a : (pair f g A L).Ends) :=
  boundaryMap (pair_point f g s t a.src) (pair_point f g s t a.tgt)

theorem split_label (a : (pair f g A L).Ends) :
    (individual (label f g s t) a).seq (arrow (site n) (splitLabel f g s t a)) =
      label (first f g A L).next (second f g A L).next (individual s) (individual t) a := by
  apply Mor.ext
  intro i m x
  have z := at_boundary (pair_point f g s t a.src) (pair_point f g s t a.tgt)
    (((individual (label f g s t) a).val i).app (m := m) x)
  let P := product (first f g A L).next (second f g A L).next U V
  exact Prod.ext (Subtype.ext (z.1.trans (congrArg (((s _).val (susp i)).app (m := m))
    (String.bead_map (p := first f g A L) (x := i) (b := a) P.fst.onNerve x))))
    (Subtype.ext (z.2.trans (congrArg (((t _).val (susp i)).app (m := m))
    (String.bead_map (p := second f g A L) (x := i) (b := a) P.snd.onNerve x))))

end
end WeakUnits.Cells.Native.Tower.Tensor
