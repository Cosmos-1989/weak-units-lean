module
public import WeakUnits.LevelDisplay
public import WeakUnits.Representation

@[expose] public section

/-! # The complete globular levels of the representative of a four-dimensional target -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

open Family
open Theta.Positive.Boundary (under closed suspended good)

open Theta.Disks (globes)
open Outer (CompleteSegal)
open Family.Mark (ValueTest step_display represents)
variable (c : Outer.Rezk X)

open Model (Level Data Valid MapOver)
open Family.Mark (fibres value_tip homSection_eq)

abbrev level₀ : Level (Cells.objects U.model.O) 4 :=
  U.D.select₀.level U.D.good₁ (by decide) (T := fun _ => X) U.map₀

abbrev level₁ : Level U.model.one 3 :=
  U.D.select₁.level U.D.good₂ (by decide) U.map₁

abbrev level₂ : Level U.model.two 2 :=
  U.D.select₂.level U.D.good₃ (by decide) U.map₂

abbrev level₃ : Level U.model.three 1 :=
  U.D.select₃.level U.D.good₄ (by decide) U.map₃

abbrev cellMap (a : U.model.three.Ends) :=
  (U.sectionMap a).thenMap (U.lastIso a).to

def level₄ : Level U.model.four 0 :=
  ⟨U.lastTarget,fun a x => (U.cellMap a).app x⟩

def levels : Data U.model where
  base := U.level₀
  one := U.level₁
  two := U.level₂
  three := U.level₃
  four := U.level₄
  to₁ := (fibres U.display₀ (U.targetComplete c).family).iso
  to₂ := (fibres U.display₁ (U.targetComplete c).family.next).iso
  to₃ := (fibres U.display₂ (U.targetComplete c).family.next.next).iso
  to₄ := (fibres U.display₃ (U.targetComplete c).family.next.next.next).iso
  cells := U.cellMap

theorem base_label {a} (x : (Cells.objects U.model.O).X a) :
    U.level₀.label a x = U.cmp₁.point x := rfl
theorem one_label {a} (x : U.model.one.X a) :
    (U.level₁.label a x).val = U.cmp₁.label x := value_tip U.display₁ a x
theorem two_label {a} (x : U.model.two.X a) :
    (U.level₂.label a x).val = U.cmp₂.label x := value_tip U.display₂ a x
theorem three_label {a} (x : U.model.three.X a) :
    (U.level₃.label a x).val = U.cmp₃.label x := value_tip U.display₃ a x
end
end Representative
end WeakUnits.Rewriting.Construction
