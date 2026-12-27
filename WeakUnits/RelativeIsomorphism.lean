module
public import WeakUnits.SelectedObjects

@[expose] public section

/-! # A relative functor bijective on objects and arrows and reflecting weak equivalences -/
namespace WeakUnits.Rezk.Kan
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {F : RelFun C D}

structure RelativeIso (F : RelFun C D) : Prop where
  injective : Function.Injective F.obj
  surjective : Function.Surjective F.obj
  faithful : ∀ {x y}, Function.Injective (F.map (a := x) (b := y))
  full : ∀ {x y}, Function.Surjective (F.map (a := x) (b := y))
  reflects : ∀ {x y} (p : C.Hom x y), D.weak (F.map p) → C.weak p

namespace RelativeIso
variable (h : RelativeIso F)

def pre (y : D.Obj) : C.Obj := (h.surjective y).choose

theorem right (y : D.Obj) : F.obj (h.pre y) = y :=
  (h.surjective y).choose_spec

theorem left (x : C.Obj) : h.pre (F.obj x) = x :=
  h.injective (h.right (F.obj x))

def back {x y : D.Obj} (p : D.Hom x y) : C.Hom (h.pre x) (h.pre y) :=
  (h.full (Selected.cast (h.right x) (h.right y) p)).choose

theorem forward_back {x y : D.Obj} (p : D.Hom x y) :
    F.map (h.back p) = Selected.cast (h.right x) (h.right y) p :=
  (h.full (Selected.cast (h.right x) (h.right y) p)).choose_spec

def inverse : RelFun D C where
  obj := h.pre
  map := h.back
  one x := h.faithful ((h.forward_back _).trans
    ((Selected.cast_one (C := D) (h.right x)).trans (F.one _).symm))
  mul {x y z} p q := by
    apply h.faithful
    rw [F.mul,h.forward_back,h.forward_back,h.forward_back]
    exact Selected.cast_mul _ _ _ _ _
  weak {x y} p s := h.reflects _ (by
    rw [h.forward_back]
    exact Selected.cast_weak (h.right x) (h.right y) p s)

theorem inv_forward : h.inverse.follow F = RelFun.identity D :=
  Selected.eq _ _ (funext h.right) (fun {a b} p =>
    HEq.trans (heq_of_eq (h.forward_back p))
      (Selected.cast_heq (C := D) (h.right a) (h.right b) p))

theorem map_cast {a b c d : C.Obj} (p : C.Hom b d) (i : a = b) (j : c = d) :
    F.map (Selected.cast i j p) =
      Selected.cast (congrArg F.obj i) (congrArg F.obj j) (F.map p) := by
  cases i
  cases j
  rfl

theorem back_forward {x y : C.Obj} (p : C.Hom x y) :
    h.back (F.map p) = Selected.cast (h.left x) (h.left y) p :=
  h.faithful ((h.forward_back (F.map p)).trans (map_cast p (h.left x) (h.left y)).symm)

theorem forward_inv : F.follow h.inverse = RelFun.identity C :=
  Selected.eq _ _ (funext h.left) (fun {a b} p =>
    HEq.trans (heq_of_eq (h.back_forward p))
      (Selected.cast_heq (C := C) (h.left a) (h.left b) p))

end RelativeIso
end
end WeakUnits.Rezk.Kan
