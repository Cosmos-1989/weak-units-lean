module
public import WeakUnits.MovingFaces
public import WeakUnits.PlanarSubstitution
public import WeakUnits.ThickenedFaces

@[expose] public section

/-! # Evaluation of lower and raised diagrams in a common presheaf -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

open PureSite Thicken
variable {J L : Cat} {W : Wide J} {Z : Wide L} {F G : Theta.Fun J L} {f : FaceMap S T}
    {A' : Layer T} {X Y : Shape J} {x y : J.Obj}

open Diagram
namespace Moving
variable {N N' : System initial.{0} (site n)} {M : System initial.{0} (site (n+1))}
    {R : Pre (siteCat (n+1))}
    (b : NatMap (pureNerve M) (R.level 0))
    (l : Moving (Reduction.top n).i (FaceMap.ident _) N' M)
    (r : Moving (raise n) (FaceMap.ident _) N M)

def onBase : NatMap (pureNerve N') ((Lower.restrict R).level 0) where
  app := by
    rintro (_|x) t
    · cases t
    exact b.app (x := some ((Lower.included n).obj x)) ((l.atShape x.val).val PUnit.unit t)
  natural := by
    rintro (_|x) (_|y) g t
    · cases t
    · cases g
    · cases t
    exact (congrArg (@b.app (some ((Lower.included n).obj x)))
      (l.natural g.val g.property ((Lower.included n).keep g.property) t)).trans
      (@b.natural (some ((Lower.included n).obj x)) (some ((Lower.included n).obj y))
        ⟨_,(Lower.included n).keep g.property⟩ _)

def onRaised : NatMap (pureNerve N) ((raised R).level 0) where
  app := by
    rintro (_|x) t
    · cases t
    exact b.app (x := some ((index n).obj x)) ((r.atShape x.val).val PUnit.unit t)
  natural := by
    rintro (_|x) (_|y) g t
    · cases t
    · cases g
    · cases t
    exact (congrArg (@b.app (some ((index n).obj x)))
      (r.natural g.val g.property ((index n).keep g.property) t)).trans
      (@b.natural (some ((index n).obj x)) (some ((index n).obj y))
        ⟨_,(index n).keep g.property⟩ _)

theorem onFace {i} {u : Native.Map (FaceMap.ident _) N N'}
    (e : Square (front i n) u l r) {x} (t : (pureNerve N).obj x) :
    ((depart R i).val x).app ((onRaised b r).app t) =
      (onBase b l).app ((Plane.Transfer.nerve u).app t) := by
  cases x with
  | none => cases t
  | some x =>
    exact (b.natural (side i n x) _).symm.trans
      (congrArg (@b.app (some ((Lower.included n).obj x))) (e x.val (embedded i n _) _ t))

end Moving

end Native
end
end WeakUnits.Cells
