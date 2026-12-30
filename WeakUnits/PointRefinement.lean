module
public import WeakUnits.SingleRefinement

@[expose] public section

/-! # Recovering a common strict source from a single realized weak equivalence -/
namespace WeakUnits.Ordinary
noncomputable section
variable {C D : Relative.{1,0}} {F : RelFun C D} {G : RelFun D C}
    {x y : C.Obj}
namespace PointRefinement

def index : Relative.{0,0} where
  Obj := Unit
  Hom _ _ := Unit
  one _ := ()
  mul _ _ := ()
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak _ := False

def atPoint (C : Relative.{1,0}) (x : C.Obj) : RelFun index C where
  obj _ := x
  map _ := C.one x
  one _ := rfl
  mul _ _ := (C.left _).symm
  weak _ e := False.elim e

def map (F : RelFun C D) (f : D.Hom (F.obj x) (F.obj y)) (h : D.weak f) :
    Change ((atPoint C x).follow F) ((atPoint C y).follow F) where
  val _ := f
  weak _ := h
  natural _ := by
    change D.mul (F.map (C.one x)) f = D.mul f (F.map (C.one y))
    rw [F.one,F.one,D.left,D.right]

end PointRefinement

/-- Both legs are actual weak arrows in the original source. -/
def CommonObject (C : Relative.{1,0}) (x y : C.Obj) :=
  ∃ m : C.Obj, ∃ (p : C.Hom m x) (q : C.Hom m y), C.weak p ∧ C.weak q

theorem SingleRefinement.of_realization (h : SingleRefinement C)
    (e : DiagramInverses F G) (f : D.Hom (F.obj x) (F.obj y)) (w : D.weak f) :
    CommonObject C x y := by
  obtain ⟨M,⟨p⟩,⟨q⟩⟩ := (h.through (A := PointRefinement.atPoint C x)
    (B := PointRefinement.atPoint C y) e).mpr
      (.step (PointRefinement.map (x := x) (y := y) F f w))
  exact ⟨M.obj (),p.val (),q.val (),p.weak (),q.weak ()⟩

end
end WeakUnits.Ordinary
