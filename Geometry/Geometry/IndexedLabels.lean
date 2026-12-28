module
public import Geometry.IndexedPresheaves
public import WeakUnits.PointLabels

@[expose] public section

/-! # Natural labellings are transformations from the discrete indexed nerve -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

variable (N : Source (Index J) I) (T : J ⥤ Full I)

def discreteData : Target (Index J) I where
  obj x := (N.obj x).const
  res f := (N.res f).const
  one z := N.one z
  mul i j z := N.mul i j z

abbrev discreteNerve := write (discreteData N)

abbrev Labelling := (Theta.Indexed.maps N (parse T)).obj 0

def labelOf (p : discreteNerve N ⟶ T) : Labelling N T where
  val x := (readMap (p.app x)).level 0
  natural f z := (parseMap p).natural f z

def extendLabel (l : Labelling N T) : Change (discreteData N) (parse T) where
  val x := NatMap.fromVertices (X := Sites.read (T.obj x)) (l.val x)
  natural := by
    intro a b t n i z
    exact (congrArg (fun u => ((parse T).obj a |>.obj t).constant u n) (l.natural i z)).trans
      ((((parse T).res i).val t).natural (Pasting.Arrow.drop n) _).symm

def labels : (discreteNerve N ⟶ T) ≃ Labelling N T where
  toFun := labelOf N T
  invFun p := fromWritten _ T (extendLabel N T p)
  left_inv p := by
    apply NatTrans.ext
    funext x
    apply read_injective
    exact Transform.fromVertices_level (K := N.obj x) (readMap (p.app x))
  right_inv p := Theta.Indexed.Section.ext fun x =>
    NatMap.at_vertices (X := Sites.read (T.obj x)) (p.val x)

end
end WeakUnits.Geometry.Sites.Diagrams
