module
public import WeakUnits.VariableLifting
public import WeakUnits.PartAsObject

@[expose] public section

/-! # The pushout product of a horizontal inclusion and a vertical retract -/
namespace WeakUnits.Theta.Site.Moving
open Pasting
variable {C : Cat} {X : SetPre C} (A D : Part X) {Y W : Simp}
    {V : Pasting.Sub Y} {B : Pasting.Sub W} {i : Map Y W} (R : Retract V B i)

def cylinder (D : Part X) (B : Pasting.Sub W) : Variable D.asPre W :=
  ⟨fun _ => B,by intro x y f s n t h; exact h⟩

def portion (A : Part X) (R : Retract V B i) {x} (s : X.obj x) : Pasting.Sub W where
  has t := B.has t ∧ (A.has s ∨ i.app (R.back.app t) = t)
  stable := by
    intro m n f t h
    exact ⟨B.stable f h.1,h.2.imp_right fun e => by rw [R.back.natural,i.natural,e]⟩

def start : Variable D.asPre W where
  space s := portion A R s.val
  grow := by
    intro x y f s n t k
    exact ⟨k.1,k.2.imp_left (fun a => A.stable f a)⟩

theorem incl : (start A D R).Le (cylinder D B) := by
  intro x s n t h
  exact h.1

def slide {x} (s : D.asPre.obj x) : Vertical.Slide ((start A D R).part (cylinder D B) s) where
  run t u := ⟨_,R.stay t.val (Arrow.time u) t.property⟩
  nat f t u := Subtype.ext (R.natural (Arrow.fromOp f) t.val (Arrow.time u)).symm
  land t := by
    refine ⟨R.stay _ _ t.property,.inr ?_⟩
    change i.app (R.back.app (R.deform t.val (Cylinder.const 0 _))) =
      R.deform t.val (Cylinder.const 0 _)
    rw [R.start,R.ret]
  stay := by
    intro n t u h
    refine ⟨R.stay _ _ t.property,h.2.imp_right ?_⟩
    intro g
    have fixed : R.deform t.val (Arrow.time u) = t.val :=
      (congrArg (fun a => R.deform a (Arrow.time u)) g.symm).trans
        ((R.fixed _ _).trans g)
    change i.app (R.back.app (R.deform t.val (Arrow.time u))) = R.deform t.val (Arrow.time u)
    rw [fixed,g]
  finish t := Subtype.ext (R.finish t.val)

end WeakUnits.Theta.Site.Moving
