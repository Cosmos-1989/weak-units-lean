module
public import Geometry.PairedLocalizations
public import WeakUnits.WordSaturation
public import WeakUnits.TamsamaniZero

@[expose] public section

/-! # Reflection of weak arrows by an equivalence on ordinary localizations with saturated source -/
namespace WeakUnits.Geometry.Categories
open CategoryTheory
noncomputable section
open Ordinary (Relative RelFun)
open Ordinary.Relative (Saturated BecomesUnit)
universe u v w z
variable {C : Relative.{u,v}} {D : Relative.{w,z}}

theorem reflects_units (F : RelFun C D) (t : Ordinary.Equivalence F.induced)
    {x y : C.Obj} {f : C.Hom x y} (h : BecomesUnit (C := D) (F.map f)) :
    BecomesUnit (C := C) f := by
  let i : Base C := ⟨x⟩
  let j : Base C := ⟨y⟩
  let p := (includeWords C).map (show i ⟶ j from f)
  let : (functor F.induced).IsEquivalence := equivalence t
  have hp : IsIso ((functor F.induced).map p) := ⟨h⟩
  exact (isIso_of_reflects_iso p (functor F.induced)).out

theorem reflects (F : RelFun C D) (s : Saturated C) (t : Ordinary.Equivalence F.induced) :
    ∀ {x y : C.Obj} (f : C.Hom x y), D.weak (F.map f) ↔ C.weak f :=
  fun f => ⟨fun h => s f (reflects_units F t (BecomesUnit.of_weak h)),F.weak _⟩

end
end WeakUnits.Geometry.Categories
