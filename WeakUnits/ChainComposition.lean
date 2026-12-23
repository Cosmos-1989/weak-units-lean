module
public import WeakUnits.Rezk

@[expose] public section

/-! # Pasting relative sections by composition of the natural weak comparisons -/
namespace WeakUnits.Rezk
open Ordinary
universe u v w z s t
variable {C : Relative.{u,v}} {D : Relative.{w,z}} {E : Relative.{s,t}}
    {A B : RelFun C C}

def whisker (F : RelFun D C) (G : RelFun C D)
    (l : Leg (restrict A (fun _ => True)) (restrict B (fun _ => True))) :
    Leg (restrict ((F.follow A).follow G) (fun _ => True))
      (restrict ((F.follow B).follow G) (fun _ => True)) where
  atObj x := G.map (l.atObj (F.obj x))
  we x := G.weak _ (l.we (F.obj x))
  square e _ :=
    (G.mul (A.map (F.map e.arrow)) (l.atObj _)).symm.trans
      ((congrArg (fun f => G.map f)
        (l.square ⟨_,_,F.map e.arrow⟩ trivial)).trans (G.mul (l.atObj _) (B.map (F.map e.arrow))))

theorem NaturalChain.whisker (h : NaturalChain A B) (F : RelFun D C) (G : RelFun C D) :
    NaturalChain ((F.follow A).follow G) ((F.follow B).follow G) := by
  induction h with
  | step l => exact .step (Rezk.whisker F G l)
  | rev _ r => exact .rev r
  | join _ _ r q => exact .join r q
  | refl => exact .refl _

theorem sections {R : RelFun C D} {Q : RelFun D C} {R' : RelFun D E} {Q' : RelFun E D}
    (h : NaturalChain (.identity D) (Q.follow R))
    (k : NaturalChain (.identity E) (Q'.follow R')) :
    NaturalChain (.identity E) ((Q'.follow Q).follow (R.follow R')) :=
  .join k (h.whisker Q' R')

end WeakUnits.Rezk
