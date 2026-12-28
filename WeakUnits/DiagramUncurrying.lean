module
public import WeakUnits.DiagramCurrying

@[expose] public section

/-! # Evaluating strict natural transformations on both axes -/

namespace WeakUnits.Ordinary.Diagrams
noncomputable section
variable {I J K : Relative.{0,0}} {C D E : Relative.{1,0}}

variable {A B : RelFun J (category I C)}

/-- Writing these projections with their underlying types makes the naturality
square explicit, including the two different orders of composition. -/
abbrev atRow (A : RelFun J (category I C)) (x : J.Obj) : RelFun I C := A.obj x

abbrev along (A : RelFun J (category I C)) {x y : J.Obj} (f : J.Hom x y) :
    Arrow (atRow A x) (atRow A y) := A.map f

def diagonal (A : RelFun J (category I C)) {x y : J.Obj} {i k : I.Obj}
    (f : J.Hom x y) (g : I.Hom i k) :
    C.Hom ((atRow A x).obj i) ((atRow A y).obj k) :=
  C.mul ((along A f).app i) ((atRow A y).map g)

theorem outer_leg (A : RelFun J (category I C)) {x y : J.Obj} (f : J.Hom x y) (i : I.Obj) :
    diagonal A f (I.one i) = (along A f).app i := by
  unfold diagonal
  rw [(atRow A y).one,C.right]

theorem inner_leg (A : RelFun J (category I C)) (x : J.Obj) {i k : I.Obj} (g : I.Hom i k) :
    diagonal A (J.one x) g = (atRow A x).map g := by
  have t : along A (J.one x) = Arrow.identity (atRow A x) := A.one x
  unfold diagonal
  rw [t]
  exact C.left _

theorem compose_diagonal (A : RelFun J (category I C)) {x y z : J.Obj} {i k l : I.Obj}
    (f : J.Hom x y) (g : I.Hom i k) (u : J.Hom y z) (v : I.Hom k l) :
    diagonal A (J.mul f u) (I.mul g v) = C.mul (diagonal A f g) (diagonal A u v) := by
  have t : along A (J.mul f u) = (along A f).comp (along A u) := A.mul _ _
  unfold diagonal
  rw [t,(atRow A z).mul]
  change C.mul (C.mul _ _) _ = _
  rw [C.assoc,C.assoc,← C.assoc ((atRow A y).map g),(along A u).natural,C.assoc]

def uncurry (A : RelFun J (category I C)) : RelFun (product J I) C where
  obj x := (atRow A x.1).obj x.2
  map f := diagonal A f.1 f.2
  one x := (inner_leg A x.1 _).trans ((atRow A x.1).one _)
  mul f g := compose_diagonal A f.1 f.2 g.1 g.2
  weak := by
    intro x y f h
    cases h with
    | outer f hf i => exact (outer_leg A f i).symm ▸ A.weak f hf i
    | inner x g hg => exact (inner_leg A x g).symm ▸ (atRow A x).weak g hg

end
end WeakUnits.Ordinary.Diagrams
