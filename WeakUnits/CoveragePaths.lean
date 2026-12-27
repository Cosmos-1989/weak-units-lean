module
public import WeakUnits.PositivePathDiagram
public import WeakUnits.PositiveCoverage
public import WeakUnits.ProductComponents

@[expose] public section

/-! # The coverage test is a union of mapping components

A path of labellings may move the entire boundary. Factor both its
endpoints through one labelling into the positive path diagram.
-/
namespace WeakUnits.Cells.Native.Recognition.PositiveFamily
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open GlobeTest (Obj space Good transfer)
open Disks (globes)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

variable {E F : B → Space (site n)} {U : Tower w S n}

open GlobeTest (endpoint paths transpose read)
variable {q p : LabelsAt U E}

theorem component (k : ∀ a, Fibrant (E a))
    (e : ∀ a, ((U.nerve a).maps (E a)).cls (q a).plain =
      ((U.nerve a).maps (E a)).cls (p a).plain) : Test U q ↔ Test U p := by
  have t (a) := Pasting.Families.lift_eq (Fibrant.mapping_kan (k a) (U.nerve a)) (e a)
  let v : LabelsAt U (fun a => paths (E a)) := fun a => transpose (t a).choose
  have s (a) := GlobeTest.good (GlobeTest.fibrant (k a))
  have l (a) := GlobeTest.good (k a)
  have h₀ (a) : (v a).seq (endpoint (E a) 0) = q a :=
    (read _ 0).trans (congrArg Mor.forget (t a).choose_spec.1)
  have h₁ (a) : (v a).seq (endpoint (E a) 1) = p a :=
    (read _ 1).trans (congrArg Mor.forget (t a).choose_spec.2)
  exact (invariant v q _ h₀ s l (fun a => GlobeTest.endpoint_weak (k a) 0)).symm.trans
    (invariant v p _ h₁ s l (fun a => GlobeTest.endpoint_weak (k a) 1))

end
end WeakUnits.Cells.Native.Recognition.PositiveFamily
