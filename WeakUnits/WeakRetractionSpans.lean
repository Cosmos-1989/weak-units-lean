module
public import WeakUnits.SingleRefinement

@[expose] public section

/-! # Common refinements descend along a weak natural retraction -/
namespace WeakUnits.Ordinary
noncomputable section
variable {C D : Relative.{1,0}} {I : Relative.{0,0}}
variable {U : RelFun C C} {A B M : RelFun I C}

def Change.returnAlong (p : Change M (A.follow U)) (r : Change U (.identity C))
    (k : Rezk.WeakLaws C) : Change M A where
  val x := C.mul (p.val x) (r.val (A.obj x))
  weak x := k.compose (p.weak x) (r.weak (A.obj x))
  natural {x y} f := by
    change C.mul (M.map f) (C.mul (p.val y) (r.val (A.obj y))) =
      C.mul (C.mul (p.val x) (r.val (A.obj x))) (A.map f)
    erw [← C.assoc,p.natural,C.assoc,C.assoc]
    exact congrArg (C.mul (p.val x)) (r.natural (A.map f))

theorem DiagramSpan.returnAlong (p : DiagramSpan (A.follow U) (B.follow U))
    (r : Change U (.identity C)) (k : Rezk.WeakLaws C) : DiagramSpan A B := by
  obtain ⟨L,⟨l⟩,⟨q⟩⟩ := p
  exact ⟨L,⟨l.returnAlong r k⟩,⟨q.returnAlong r k⟩⟩

theorem SingleRefinement.weakRetract (s : SingleRefinement D) (k : Rezk.WeakLaws C)
    {F : RelFun C D} {G : RelFun D C} (r : Change (F.follow G) (.identity C)) :
    SingleRefinement C := by
  intro J X Y z
  exact DiagramSpan.returnAlong (U := F.follow G) ((s (z.post F)).post G) r k

end
end WeakUnits.Ordinary
