module
public import WeakUnits.NativeSelected
public import WeakUnits.NativeMarkIso
public import WeakUnits.RealizedHoms

@[expose] public section

/-! # Unconditional hom comparisons for the representatives constructed from complete targets -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

open Native Native.FourNerve

open Family.Mark (fibres)
open Assembly (Realized)

theorem respects₀ : U.nativeLevel₀.Respects (D₀ U.model) U.marks₀ :=
  fun _ => U.reflects

theorem respects₁ : U.nativeLevel₁.Respects (D₁ U.model) U.marks₁ :=
  U.nativeLevel₁.inherit_marks (M := U.D.select₀) (h := by decide)
    (D := D₀ U.model) (E := U.marks₀) U.respects₀

theorem respects₂ : U.nativeLevel₂.Respects (D₂ U.model) U.marks₂ :=
  U.nativeLevel₂.inherit_marks (M := U.D.select₁) (h := by decide)
    (D := D₁ U.model) (E := U.marks₁) U.respects₁

theorem respects₃ : U.nativeLevel₃.Respects (D₃ U.model) U.marks₃ :=
  U.nativeLevel₃.inherit_marks (M := U.D.select₂) (h := by decide)
    (D := D₂ U.model) (E := U.marks₂) U.respects₂

theorem respects₄ : U.nativeLevel₄.Respects (D₄ U.model) U.marks₄ :=
  U.nativeLevel₄.inherit_marks (M := U.D.select₃) (h := by decide)
    (D := D₃ U.model) (E := U.marks₃) U.respects₃

variable (c : Outer.Rezk X)
include c

theorem native_comparisons : HomComparison U.model := by
  have v := U.realized_homs c
  have a := (Assembly.realizes U.marks₀ (Y := fun _ => X) U.map₀ (U.stable₀ c)
    (fun _ => U.targetComplete c)).1
  constructor
  · exact Image.correct (n := 3) (M := U.D.select₀) (G := U.D.good₁)
      (N := first U.model) U.nativeLevel₁ (h := by decide)
      (p := U.map₀) (q := U.map₁) (D := D₀ U.model) (E := U.marks₀)
      (fibres U.display₀ (U.targetComplete c).family)
      U.respects₀ a v.1.1
  · exact Image.correct (n := 2) (M := U.D.select₁) (G := U.D.good₂)
      (N := second U.model) U.nativeLevel₂ (h := by decide)
      (p := U.map₁) (q := U.map₂) (D := D₁ U.model) (E := U.marks₁)
      (fibres U.display₁ (U.targetComplete c).family.next)
      U.respects₁ v.1.1 v.2.1.1
  · exact Image.correct (n := 1) (M := U.D.select₂) (G := U.D.good₃)
      (N := third U.model) U.nativeLevel₃ (h := by decide)
      (p := U.map₂) (q := U.map₃) (D := D₂ U.model) (E := U.marks₂)
      (fibres U.display₂ (U.targetComplete c).family.next.next)
      U.respects₂ v.2.1.1 v.2.2.1.1
  · exact Image.correct (n := 0) (M := U.D.select₃) (G := U.D.good₄)
      (N := last U.model) U.nativeLevel₄ (h := by decide)
      (p := U.map₃) (q := U.map₄) (D := D₃ U.model) (E := U.marks₃)
      (fibres U.display₃ (U.targetComplete c).family.next.next.next)
      U.respects₃ v.2.2.1.1 v.2.2.2.1

theorem native_detection {Y : Pre (theta 4)} (V : Representative Y)
    (d : Outer.Rezk Y) {f : StrictMap U.model V.model} (h : StrictMap.Unital f) :
    Realization.Pointwise (FourNerve.action h) ↔ StrictMap.Weak f :=
  FourNerve.detects h (U.native_comparisons c) (V.native_comparisons d)
    (U.coherent c) (V.coherent d)

end
end Representative
end WeakUnits.Rewriting.Construction
