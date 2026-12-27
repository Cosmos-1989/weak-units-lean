module
public import WeakUnits.MovingSeed

@[expose] public section

/-! # The pure nerve on the first three layers and its inclusion at height four -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

open Diagram PureSite Thicken
namespace AtThree
open Native.String (point bead)
variable (D : Four.{0})

def last := constant D.three (site 0)
def middle : System D.one.next (site 1) := grow (by decide) (last D)
def first : System (objects D.O).next (site 2) := grow (by decide) (middle D)
def all : System initial (site 3) := grow (by decide) (first D)

def include₂ : Moving (Reduction.top 1).i (Step.ident D.one).next
    (middle D) (FourNerve.second D) :=
  (Moving.pin (A := D.three) (by decide) (FourNerve.last D)).step (p := Step.ident D.two)
    (by decide)

def include₁ : Moving (Reduction.top 2).i (Step.ident (objects D.O)).next
    (first D) (FourNerve.first D) :=
  (include₂ D).step (p := Step.ident D.one) (by decide)

def include₀ : Moving (Reduction.top 3).i (FaceMap.ident initial)
    (all D) (FourNerve.all D) :=
  (include₁ D).step (p := Step.ident (objects D.O)) (by decide)

abbrev Labels (Y : Pre (siteCat 3)) := NatMap (pureNerve (all D)) (Y.level 0)
abbrev FullLabels (R : Pre (siteCat 4)) := NatMap (pureNerve (FourNerve.all D)) (R.level 0)

variable {D} {R : Pre (siteCat 4)}
def truncate (b : FullLabels D R) : Labels D (Lower.restrict R) :=
  Moving.onBase b (include₀ D)

end AtThree

end Native
end
end WeakUnits.Cells
