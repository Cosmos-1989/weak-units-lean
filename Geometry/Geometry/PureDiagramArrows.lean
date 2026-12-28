module
public import Geometry.PositiveInjective

@[expose] public section

/-! # Natural transformations on the positive site as indexed maps -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Theta.Positive
variable {W : Wide I} {R S : Target (Index J) (Augmented.cat W)}
    {T : J ⥤ PositiveDiagram W}

theorem change_ext {A B : Target (Index J) I} {p q : Change A B} (e : p.val = q.val) : p = q := by
  cases p
  cases q
  cases e
  rfl

def viaEmpty (h : EmptyAt R) : Change R (extend T) ≃ (restrictIndex R ⟶ T) where
  toFun := onSite
  invFun := liftAway h
  right_inv := restrict_lift h
  left_inv p := by
    have e : (liftAway h (onSite p)).val = p.val := by
      funext a
      apply Transform.ext
      rintro (_|x) n z
      · exact (h a n z).elim
      rfl
    exact change_ext e

variable (N : Source (Index J) I) (B : Target (Index J) I)

def atVertices (f : Change (discreteData N) B) : (Theta.Indexed.maps N B).obj 0 where
  val x := (f.val x).level 0
  natural i s := f.natural i s

def onVertices (p : (Theta.Indexed.maps N B).obj 0) : Change (discreteData N) B where
  val x := NatMap.fromVertices (X := B.obj x) (p.val x)
  natural := by
    intro a b t n i z
    exact (congrArg (fun u => ((B.obj a).obj t).constant u n) (p.natural i z)).trans
      (((B.res i).val t).natural (Pasting.Arrow.drop n) _).symm

def vertexEquiv : Change (discreteData N) B ≃ (Theta.Indexed.maps N B).obj 0 where
  toFun := atVertices N B
  invFun := onVertices N B
  left_inv f := by
    have e : (onVertices N B (atVertices N B f)).val = f.val :=
      funext fun a => Transform.fromVertices_level (f.val a)
    exact change_ext e
  right_inv p := Theta.Indexed.Section.ext fun a => NatMap.at_vertices (X := B.obj a) (p.val a)

def pureLabels (L : Source (Index J) (Augmented.cat W)) (h : EmptyAt (discreteData L))
    (T : J ⥤ PositiveDiagram W) :
    (restrictIndex (discreteData L) ⟶ T) ≃ (Theta.Indexed.maps L (extend T)).obj 0 :=
  (viaEmpty h).symm.trans (vertexEquiv L (extend T))

end
end WeakUnits.Geometry.Sites.Diagrams
