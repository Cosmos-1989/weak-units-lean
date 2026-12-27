module
public import WeakUnits.CompleteFullFaithful

@[expose] public section

/-! # Mapping spaces at the images of the original objects of a relative category -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {X Y Z : Space.{1} 1} {g : Hom X Y} {F : RelFun C D}

def objectChain (C : Relative.{1,0}) (x : C.Obj) : Chain C 0 where
  point _ := x
  arrow _ := C.one x
  unit _ := rfl
  law _ _ := C.left _

def objectOf (h : Ids C) (x : C.Obj) : Object (CSS.presentation C) :=
  (localize h).app (p := zero 1) (k := 0) (objectChain C x)

theorem on_objectChain (F : RelFun C D) (x : C.Obj) :
    (onOrdinary F).app (p := zero 1) (k := 0) (objectChain C x) =
      objectChain D (F.obj x) := by
  unfold objectChain onOrdinary
  dsimp
  simp only [F.one]
  rfl

theorem on_objects (F : RelFun C D) (h : Ids C) (k : Ids D) (x : C.Obj) :
    (CSS.induced F).app (objectOf h x) = objectOf k (F.obj x) :=
  congrArg ((localize k).app (p := zero 1) (k := 0)) (on_objectChain F x)

abbrev maps (h : Ids C) (x y : C.Obj) :=
  fixedHom (CSS.presentation C) (objectOf h x) (objectOf h y)

theorem maps_kan (h : Ids C) (x y : C.Obj) : Fibrant (maps h x y) :=
  arrows_kan (CSS.isComplete _) _ _

def matched (g : Hom X Y) {x y : Object X} {a b : Object Y}
    (e : g.app x = a) (j : g.app y = b) : Hom (fixedHom X x y) (fixedHom Y a b) where
  app t := ⟨g.app t.val,by
    subst a b
    exact ((onArrows g x y).app t).property⟩
  nat c s t := Subtype.ext (g.nat _ _ _)

theorem matched_equivalence (d : DK g) {x y : Object X} {a b : Object Y}
    (e : g.app x = a) (j : g.app y = b) : Invertible (matched g e j) := by
  subst a b
  exact d.arrows x y

def action (F : RelFun C D) (h : Ids C) (k : Ids D) (x y : C.Obj) :
    Hom (maps h x y) (maps k (F.obj x) (F.obj y)) :=
  matched (CSS.induced F) (on_objects F h k x) (on_objects F h k y)

theorem mapping_equivalence (h : Ids C) (k : Ids D) (d : Equivalence F) (x y : C.Obj) :
    Invertible (action F h k x y) :=
  matched_equivalence (on_completions h k d) _ _

end
end WeakUnits.Rezk.Kan.MG
