module
public import WeakUnits.SelectedLabelTests
public import WeakUnits.RepresentativeNerve
public import WeakUnits.RepresentativeObjects
public import WeakUnits.LastHom
public import WeakUnits.FourAsTower

@[expose] public section

/-! # The selected cells cover the positive nerve over every prescribed boundary -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)
open Theta.Positive
noncomputable section
open Native Native.FourNerve
open Family.Mark (fibres)
open Native.Recognition (Covers)

theorem covers₄ : Covers (stage₄ U.model)
    (Image.labelling (U := stage₄ U.model) U.nativeLevel₄ U.map₄) :=
  Image.last_label (U := stage₄ U.model) U.nativeLevel₄ U.map₄ U.last_weak

variable (c : Outer.Rezk X)
include c

theorem covers₃ : Covers (stage₃ U.model)
    (Image.labelling (U := stage₃ U.model) U.nativeLevel₃ U.map₃) :=
  Image.step_label (U := stage₄ U.model) (M := U.D.select₃) (G := U.D.good₄)
    (h := by decide) (p := U.map₃) (q := U.map₄) U.nativeLevel₄
    (fibres U.display₃ (U.targetComplete c).family.next.next.next)
    (fun e => (U.complete_homs c).2.2.1 _ e.src e.tgt)
    (fun e => (U.complete_homs c).2.2.2 _ e.src e.tgt)
    U.points₃ U.covers₄

theorem covers₂ : Covers (stage₂ U.model)
    (Image.labelling (U := stage₂ U.model) U.nativeLevel₂ U.map₂) :=
  Image.step_label (U := stage₃ U.model) (M := U.D.select₂) (G := U.D.good₃)
    (h := by decide) (p := U.map₂) (q := U.map₃) U.nativeLevel₃
    (fibres U.display₂ (U.targetComplete c).family.next.next)
    (fun e => (U.complete_homs c).2.1 _ e.src e.tgt)
    (fun e => (U.complete_homs c).2.2.1 _ e.src e.tgt)
    U.points₂ (U.covers₃ c)

theorem covers₁ : Covers (stage₁ U.model)
    (Image.labelling (U := stage₁ U.model) U.nativeLevel₁ U.map₁) :=
  Image.step_label (U := stage₂ U.model) (M := U.D.select₁) (G := U.D.good₂)
    (h := by decide) (p := U.map₁) (q := U.map₂) U.nativeLevel₂
    (fibres U.display₁ (U.targetComplete c).family.next)
    (fun e => (U.complete_homs c).1 _ e.src e.tgt)
    (fun e => (U.complete_homs c).2.1 _ e.src e.tgt)
    U.points₁ (U.covers₂ c)

theorem covers₀ : Covers (FourNerve.tower U.model)
    (Image.labelling (U := FourNerve.tower U.model) (T := fun _ => X) U.nativeLevel₀ U.map₀) :=
  Image.step_label (U := stage₁ U.model) (M := U.D.select₀) (G := U.D.good₁)
    (h := by decide) (p := U.map₀) (q := U.map₁) U.nativeLevel₁
    (fibres U.display₀ (U.targetComplete c).family)
    (fun _ => U.targetComplete c)
    (fun e => (U.complete_homs c).1 _ e.src e.tgt)
    U.points₀ (U.covers₁ c)

end
end Representative
end WeakUnits.Rewriting.Construction
