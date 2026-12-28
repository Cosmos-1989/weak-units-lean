module
public import WeakUnits.DiagramProductSpans

@[expose] public section

/-! # Lifting diagram inverses to all marked functor categories -/

namespace WeakUnits.Ordinary.Diagrams
noncomputable section
variable {I J K : Relative.{0,0}} {C D E : Relative.{1,0}}

def whisker (I : Relative.{0,0}) {F G : RelFun C D} (t : Change F G) :
    Change (post I F) (post I G) where
  val A := ⟨fun i => t.val ((A : RelFun I C).obj i),
    fun f => t.natural ((A : RelFun I C).map f)⟩
  weak _ _ := t.weak _
  natural a := Arrow.ext fun i => t.natural (Arrow.app a i)

theorem whisker_zigzag (I : Relative.{0,0}) {F G : RelFun C D} (h : Zigzag F G) :
    Zigzag (post I F) (post I G) := by
  induction h with
  | step t => exact .step (whisker I t)
  | refl => exact .refl _
  | rev _ a => exact .rev a
  | join _ _ a b => exact .join a b

theorem inverses (I : Relative.{0,0}) {F : RelFun C D} {G : RelFun D C}
    (h : DiagramInverses F G) : DiagramInverses (post I F) (post I G) :=
  ⟨on_diagrams I h.1,whisker_zigzag I h.2⟩

theorem restriction (g : RelFun J I) (F : RelFun C D) :
    (pre C g).follow (post J F) = (post I F).follow (pre D g) := rfl

theorem evaluation (F : RelFun C D) (i : I.Obj) :
    (evaluate C i).follow F = (post I F).follow (evaluate D i) := rfl

theorem comp (I : Relative.{0,0}) (F : RelFun C D) (G : RelFun D E) :
    post I (F.follow G) = (post I F).follow (post I G) := rfl

theorem unit (I : Relative.{0,0}) (C : Relative.{1,0}) :
    post I (RelFun.identity C) = RelFun.identity (category I C) := rfl

theorem strict_comparison {F : RelFun C D} {G : RelFun D C}
    (h : DiagramInverses F G) (r : SingleRefinement C) (I : Relative.{0,0}) :
    DiagramInverses (post I F) (post I G) ∧
    ∀ (J : Relative.{0,0}) (A B : RelFun J (category I C)), DiagramSpan A B ↔
      Zigzag (A.follow (post I F)) (B.follow (post I F)) :=
  ⟨inverses I h,fun _ _ _ => SingleRefinement.through (refinement I r) (inverses I h)⟩

end
end WeakUnits.Ordinary.Diagrams
