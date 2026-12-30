module
public import Geometry.PureFamilyTargets
public import Geometry.LocalizedArrowAction

@[expose] public section

/-! # Representatives and restriction of a diagram class to every index -/
namespace WeakUnits.Geometry.Sites.PureAmbient.Families
open CategoryTheory Opposite Categories
open scoped Simplicial
open Theta Positive
open Ordinary (Relative RelFun)
noncomputable section
variable {I : Theta.Cat} {W : Wide I} {J : Type} [Category.{0} J]
    {A B Z : J ⥤ PositiveDiagram W}
open WeakUnits.Geometry.Localization Rezk.Kan Joyal.Marked
variable {K L : SSet.{1}} {i : original (diagrams W) ⟶ K}
    {j : original (family J W) ⟶ L}
abbrev ArrowAt (j : original (family J W) ⟶ L)
    (A Z : J ⥤ PositiveDiagram W) :=
  (chosenHo j).obj (atObj A) ⟶ (chosenHo j).obj (atObj Z)

def restrict (n : IsLocalization (marked _) j) (m : IsLocalization (marked _) i)
    (a : ArrowAt j A Z) (x : J) :
    (chosenHo i).obj (obj (A.obj x)) ⟶ (chosenHo i).obj (obj (Z.obj x)) :=
  Targets.send n m (point W x) (A := atObj A) (B := atObj Z) a

def ClassOf (a : ArrowAt j A Z) (p : A ⟶ Z) :=
  (chosenHo j).map (X := atObj A) (Y := atObj Z) p = a

theorem ClassOf.app {p : A ⟶ Z} {a : ArrowAt j A Z} (e : ClassOf a p)
    (n : IsLocalization (marked _) j) (m : IsLocalization (marked _) i) (x : J) :
    (chosenHo i).map (X := obj (A.obj x)) (Y := obj (Z.obj x)) (p.app x) =
      restrict n m a x := by
  unfold ClassOf at e
  rw [← e]
  exact (Targets.send_map n m (point W x) (A := atObj A) (B := atObj Z) p).symm

theorem represent (n : IsLocalization (marked _) j) (h : Diagrams.PositiveFibrant Z)
    (a : ArrowAt j A Z) : ∃ p : A ⟶ Z, ClassOf a p :=
  Targets.represents n (target h) a

theorem realize_iso (n : IsLocalization (marked _) j) (h : Diagrams.PositiveFibrant Z)
    (a : (chosenHo j).obj (atObj A) ≅ (chosenHo j).obj (atObj Z)) :
    ∃ p : A ⟶ Z, (∀ x t, Small.weak ((p.app x).app t)) ∧ ClassOf a.hom p :=
  Targets.realize_iso n (saturated J W) (target h) a

end
end WeakUnits.Geometry.Sites.PureAmbient.Families
