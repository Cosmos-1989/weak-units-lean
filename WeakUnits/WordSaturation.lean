module
public import WeakUnits.Ordinary

@[expose] public section

/-! # Saturation detected in the word localization -/

namespace WeakUnits.Ordinary
universe u v w z
variable {A : Category.{u,v}} {B : Category.{w,z}}
variable {C : Relative.{u,v}} {D : Relative.{w,z}}

/-- Invertibility of a specified arrow, retaining its endpoints. -/
def UnitArrow {a b : A.Obj} (f : A.Hom a b) :=
  ∃ g : A.Hom b a, A.mul f g = A.one a ∧ A.mul g f = A.one b

theorem UnitArrow.map {a b : A.Obj} {f : A.Hom a b} (h : UnitArrow (A := A) f)
    (F : Fun A B) : UnitArrow (A := B) (F.map f) := by
  obtain ⟨g,l,r⟩ := h
  exact ⟨F.map g, (F.mul f g).symm.trans ((congrArg F.map l).trans (F.one _)),
    (F.mul g f).symm.trans ((congrArg F.map r).trans (F.one _))⟩

namespace Relative

def BecomesUnit {a b : C.Obj} (f : C.Hom a b) :=
  UnitArrow (A := C.loc) (C.embed.map f)

def Saturated (C : Relative.{u,v}) :=
  ∀ {a b : C.Obj} (f : C.Hom a b), BecomesUnit (C := C) f → C.weak f

theorem BecomesUnit.of_weak {a b : C.Obj} {f : C.Hom a b} (h : C.weak f) :
    BecomesUnit (C := C) f :=
  ⟨(C.invert f h).inv,(C.invert f h).unit,(C.invert f h).counit⟩

theorem BecomesUnit.test {a b : C.Obj} {f : C.Hom a b} (h : BecomesUnit (C := C) f)
    (F : Fun C.toCategory B) (t : Inverts (C := C) F) :
    UnitArrow (A := B) (F.map f) :=
  UnitArrow.map h (lift F t)

theorem BecomesUnit.map {a b : C.Obj} {f : C.Hom a b} (h : BecomesUnit (C := C) f)
    (F : RelFun C D) : BecomesUnit (C := D) (F.map f) :=
  UnitArrow.map h F.induced

theorem Saturated.iff {a b : C.Obj} (h : Saturated C) (f : C.Hom a b) :
    C.weak f ↔ BecomesUnit (C := C) f :=
  ⟨BecomesUnit.of_weak,h f⟩

theorem Saturated.of_detects (h : Saturated D) (F : RelFun C D)
    (d : ∀ {a b : C.Obj} (f : C.Hom a b), D.weak (F.map f) ↔ C.weak f) : Saturated C :=
  fun _ e => (d _).mp (h _ (e.map F))

end Relative

end WeakUnits.Ordinary
