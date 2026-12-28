module
public import WeakUnits.ThetaToGrid
public import WeakUnits.AlgebraicSource

@[expose] public section

/-! # Globular labels over designated endpoints of complete Θ₄-spaces -/

namespace WeakUnits.Theta.Direct
open Site Positive Cells.Algebraic
open Ordinary (RelFun)
noncomputable section

/-! ## Globular labels in the actual iterated hom fibres -/
open WeakUnits.Cells Collapse.Wreath
variable {B : Type} {d n : Nat} {S : Signature B d} {A : Layer S}
abbrev Names (A : Layer S) (Y : B → Pre (theta n)) :=
  ∀ b, A.X b → ((Y b).obj (theta n).pt).obj 0
def Reads {Y : B → Pre (theta n)} (R : Parallel A) (l : Names A Y) :=
  ∀ b, StrictMap.OnFibre (l b) (R b) (Pasting.ConnectedBy _)
def rooms {Y : B → Pre (theta (n+1))} (l : Names A Y) (b : A.Ends) : Pre (theta n) :=
  hom (C := theta n) (Y b.wall) (l _ b.src) (l _ b.tgt)
structure GlobeLabels (U : Four.{0}) (X : Pre (theta 4)) where
  l₀ : Names (objects U.O) (fun _ => X)
  l₁ : Names U.one (rooms (n := 3) l₀)
  l₂ : Names U.two (rooms (n := 2) l₁)
  l₃ : Names U.three (rooms (n := 1) l₂)
  l₄ : Names U.four (rooms (n := 0) l₃)
  r₀ : Reads (A := objects U.O) (n := 4) (Y := fun _ => X) (fun _ => StrictMap.rel0 U) l₀
  r₁ : Reads U.rel1 l₁
  r₂ : Reads U.rel2 l₂
  r₃ : Reads U.rel3 l₃
  r₄ : Reads U.equal4 l₄
def Labelled (F : RelFun source (spaces 4)) :=
  ∃ L : ∀ X : source.Obj, GlobeLabels X.val (F.obj X).val, ∀ {X Y : source.Obj} (f : source.Hom X Y),
    let g := (F.map f).val
    (∀ x : X.val.O, (g (theta 4).pt).app ((L X).l₀ .unit x) = (L Y).l₀ .unit (f.val.obj x)) ∧
    (∀ b x, (g (susp (theta 3).pt)).app ((L X).l₁ b x).val = ((L Y).l₁ _ (f.val.one.val b x)).val) ∧
    (∀ b x, (g (susp (susp (theta 2).pt))).app ((L X).l₂ b x).val.val =
      ((L Y).l₂ _ (f.val.two.val b x)).val.val) ∧
    (∀ b x, (g (susp (susp (susp (theta 1).pt)))).app ((L X).l₃ b x).val.val.val =
      ((L Y).l₃ _ (f.val.three.val b x)).val.val.val) ∧
    ∀ b x, (g (susp (susp (susp (susp (theta 0).pt))))).app ((L X).l₄ b x).val.val.val.val =
      ((L Y).l₄ _ (f.val.four.val b x)).val.val.val.val

end
end WeakUnits.Theta.Direct
