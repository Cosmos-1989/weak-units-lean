module
public import WeakUnits.FixedPresentation
public import WeakUnits.GlobeChange

@[expose] public section

/-! # Naturality of transported labels on all five globes -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
open Collapse.Wreath
variable {F H : RelFun source (spaces 4)}

theorem naturality_at (w : Change F H) {X Y : source.Obj} (f : source.Hom X Y)
    (t : (theta 4).Obj) (x : ((F.obj X).val.obj t).obj 0) :
    ((H.map f).val t).app (((w.val X).val t).app x) =
      ((w.val Y).val t).app (((F.map f).val t).app x) :=
  congrArg (fun g : (spaces 4).Hom (F.obj X) (H.obj Y) =>
    (g.val t).app (m := 0) x) (w.natural f).symm

theorem Labelled.change (l : Labelled F) (w : Change F H) : Labelled H := by
  obtain ⟨L,p⟩ := l
  refine ⟨fun X => (L X).along (X := F.obj X) (Y := H.obj X) (w.val X) (w.weak X),?_⟩
  intro X Y f
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := p f
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x
    exact (naturality_at w f (theta 4).pt ((L X).l₀ .unit x)).trans
      (congrArg ((w.val Y).val (theta 4).pt).app (h₀ x))
  · intro b x
    exact (naturality_at w f (susp (theta 3).pt) ((L X).l₁ b x).val).trans
      (congrArg ((w.val Y).val (susp (theta 3).pt)).app (h₁ b x))
  · intro b x
    exact (naturality_at w f (susp (susp (theta 2).pt)) ((L X).l₂ b x).val.val).trans
      (congrArg ((w.val Y).val (susp (susp (theta 2).pt))).app (h₂ b x))
  · intro b x
    exact (naturality_at w f (susp (susp (susp (theta 1).pt))) ((L X).l₃ b x).val.val.val).trans
      (congrArg ((w.val Y).val (susp (susp (susp (theta 1).pt)))).app (h₃ b x))
  · intro b x
    exact (naturality_at w f (susp (susp (susp (susp (theta 0).pt)))) ((L X).l₄ b x).val.val.val.val).trans
      (congrArg ((w.val Y).val (susp (susp (susp (susp (theta 0).pt))))).app (h₄ b x))

theorem Presentation.transport {G : RelFun (spaces 4) source} (p : Presentation F G)
    (w : Change F H) : Presentation H G :=
  p.change w (p.1.change w)

end
end WeakUnits.Theta.Direct
