module
public import WeakUnits.EdgeClassCancellation

@[expose] public section

/-! # Closure of arbitrary marks under tests into complete Segal spaces -/
namespace WeakUnits.Rezk.Kan.MG.Closure
open Tamsamani Transfer
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Rows (act)
noncomputable section
variable {C D : Relative.{1,0}} {A B Z : Space.{1} 1}
    {i : Hom (ordinary C) A} {j : Hom (ordinary D) B}
    {a b c : C.Obj} {f : C.Hom a b} {g : C.Hom b c}
open Universal (Localizes)

/-- The original category, with precisely the arrows inverted by every
complete Segal test that inverts the given marks. -/
def forced (C : Relative.{1,0}) {a b : C.Obj} (f : C.Hom a b) : Prop :=
  ∀ {A : Space.{1} 1}, CSS.Complete A → ∀ i : Hom (ordinary C) A,
    InvertsMarks i → tested i f

def close (C : Relative.{1,0}) : Relative.{1,0} where
  toCategory := C.toCategory
  weak := forced C

theorem contains (h : C.weak f) : forced C f :=
  fun _ _ e => e (segment (A := C) f) h

theorem ids (C : Relative.{1,0}) : Ids (close C) :=
  fun x {_} _ i _ => identities i x

theorem laws (C : Relative.{1,0}) : WeakLaws (close C) where
  compose {_ _ _ f g} h k {_} d u v := (right (C := C) (i := u) (f := f) (g := g) d (k d u v)).mp (h d u v)
  cancel {_ _ _ f g} k w {_} d u v := (right (C := C) (i := u) (f := f) (g := g) d (k d u v)).mpr (w d u v)

theorem later (h : forced C f) (k : forced C (C.mul f g)) : forced C g :=
  fun d u v => (left (g := g) d (h d u v)).mpr (k d u v)

def extend (F : RelFun C D) : RelFun (close C) (close D) where
  toFun := F.toFun
  weak := by
    intro x y u h Z d m v
    have k : InvertsMarks ((onOrdinary F).comp m) := fun z w => v _ (carries F z w)
    have l := h d _ k
    change Weak Z (m.app (p := edge) (k := 0)
      ((onOrdinary F).app (p := edge) (k := 0) (segment (A := C) u))) at l
    exact (congrArg (fun t => Weak Z (m.app (p := edge) (k := 0) t))
      (segment_natural F u 0)).mp l

def includeMarks (C : Relative.{1,0}) : RelFun C (close C) where
  toFun := (RelFun.identity C).toFun
  weak _ w := contains w

end
end WeakUnits.Rezk.Kan.MG.Closure
