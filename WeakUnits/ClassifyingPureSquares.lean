module
public import WeakUnits.PureLabelSquares
public import WeakUnits.FourLabelSquares

@[expose] public section

/-! # Detecting units and weak equivalences from a square of pure labels -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}
open FourNerve
variable {X : Pre (theta 4)}
variable {B : Four.{0}} {W : Pre (siteCat 4)} {w : AtThree.FullLabels B W}
    {Y : Pre (theta 4)} {u : Presents X Z} {t : Presents Y W}
    {p : StrictMap A B} {g : Transform X Y} {r : Transform Z W}

namespace PureSquare
open Classified
open Native.Recognition.Rectangular (maps restrictLabel square_iff)

abbrev rowOf (q : Mor (nerve A) (Positive.restrict (site 4) X)) : Rectangular.Label A X :=
  (Ran.coherent (Rect.rho 4) (nerve A) (Positive.restrict (site 4) X)).app q.plain

theorem rowTests (k : Outer.CompleteSegal X)
    (q : Mor (nerve A) (Positive.restrict (site 4) X))
    (c : ComponentComparison (restricted q u)) : Rectangular.Tests A (rowOf q) :=
  (Native.Recognition.Rectangular.strict (fun _ => k) (asFamily q)).mpr
    (covers_from_pure q u k.fibrant.injective c)

variable (k : Outer.CompleteSegal X) (x : Rect.Multi.Top X)
    (l : Outer.CompleteSegal Y) (y : Rect.Multi.Top Y)
    (a : Over u t g r) (c : ComponentComparison v) (d : ComponentComparison w)
    {f : Transform (real A) X} {h : Transform (real B) Y}
    (i : InducesLabel u v f) (j : InducesLabel t w h)

abbrev readMap (f : Transform (real A) X) :=
  (Realization.insert (marks A)).seq (arrow (site 4) f)

include l a i j

theorem rows (e : PureSquare p r v w) :
    Rectangular.Compatible p g (rowOf (readMap f)) (rowOf (readMap h)) :=
  ((square_iff (m := strict p) (g := fun _ => g) (q := asFamily (readMap f))
    (p := asFamily (readMap h)) (u := restrictLabel (asFamily (readMap f)))
    (v := restrictLabel (asFamily (readMap h))) (fun _ => l)
    (fun _ => rfl) (fun _ => rfl)).mpr
      (fun _ => (positive_iff l a i j).mp e)) .unit

theorem natural_iff (b : StrictMap.Unital p) :
    PureSquare p r v w ↔ Related (f.thenMap g) ((action b).thenMap h) := by
  constructor
  · intro e
    exact Native.Recognition.Rectangular.commute_class l (marked b) g f h
      ((positive_iff l a i j).mp e)
  intro e
  apply (positive_iff l a i j).mpr
  have z := congrArg (Positive.restriction (site 4) (real A) Y).components e
  have s := congrArg ((Realization.insert (marks A)).into
    (Positive.restrict (site 4) Y)).components z
  exact s.trans (congrArg (fun q : Mor (nerve A) (Positive.restrict (site 4) (real B)) =>
    ((nerve A).maps (Positive.restrict (site 4) Y)).cls
      (q.seq (arrow (site 4) h)).plain) (Recursive.natural b))

include k x y c d

theorem unital (e : PureSquare p r v w) : StrictMap.Unital p :=
  (Rectangular.unital_iff k x (rowTests (u := u) k (readMap f) (c.along u.fibrant (Eq.symm i)))
    l y (rowTests (u := t) l (readMap h) (d.along t.fibrant (Eq.symm j)))).mpr
      ⟨g,rows l a i j e⟩

theorem weak_iff (e : PureSquare p r v w) : StrictMap.Weak p ↔ Realization.Pointwise g :=
  Rectangular.weak_iff k x (rowTests (u := u) k (readMap f) (c.along u.fibrant (Eq.symm i)))
    l y (rowTests (u := t) l (readMap h) (d.along t.fibrant (Eq.symm j))) (rows l a i j e)

theorem characterize :
    PureSquare p r v w ↔ ∃ b : StrictMap.Unital p, Related (f.thenMap g) ((action b).thenMap h) :=
  ⟨fun e => ⟨unital k x l y a c d i j e,(natural_iff l a i j _).mp e⟩,
    fun ⟨b,h⟩ => (natural_iff l a i j b).mpr h⟩

end PureSquare

end
end WeakUnits.Theta.Indexed
