module
public import WeakUnits.NativePointProducts

@[expose] public section

/-! # The actual four sets of markings agree with the realized identity classes -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

namespace FourNerve
variable {U V L : Four.{0}} (u : StrictMap U V) (v : StrictMap V L)

open Labels (FamilyOf down Correct Related)
open Labels.Arrays (LayerTest)
open Rect.Prolong.Tables (ProductCompatible)

open Native.String (point bead readBead peel)
open Labels.Arrays (UnitMarking IsIdentity Closed)
open Labels (atoms ClassOf)
open Disks (globes)

open Labels.Arrays (ProductMarks point_marks top_marks point_pairs point_units atom_pairs
  down_products up_products high_marks layer_of_correct)
namespace HomComparison
variable (k : HomComparison U)

theorem mark₃ (U : Four.{0}) : UnitMarking (n := 0) (N := last U) (h := by decide) (D₃ U) :=
  top_marks (h := by decide) (L := U.four) (marks₃ U)

theorem pair₃ (U : Four.{0}) :
    CompatibleUnits (atoms (n := 0) (last U)) 3 rfl (ClassOf (D₄ U)) ↔
      CompatibleUnits U.four 3 rfl U.equal4 := by
  rw [Labels.ground_eq]
  exact Iff.rfl

include k

theorem mark₂ : UnitMarking (n := 1) (N := third U) (h := by decide) (D₂ U) :=
  point_marks (n := 0) (L := U.three) (K := last U) (j' := by decide) (h := by decide)
    (F := D₂ U) k.rel₃ (marks₂ U)

theorem pair₂ :
    CompatibleUnits (atoms (n := 1) (third U)) 2 rfl (ClassOf (D₃ U)) ↔
      CompatibleUnits U.three 2 rfl U.rel3 :=
  point_pairs (n := 0) (L := U.three) (K := last U) (j' := by decide) (h := by decide)
    (F := D₂ U) k.rel₃

theorem mark₁ : UnitMarking (n := 2) (N := second U) (h := by decide) (D₁ U) :=
  point_marks (n := 1) (L := U.two) (K := third U) (j' := by decide) (h := by decide)
    (F := D₁ U) k.rel₂ (marks₁ U)

theorem pair₁ :
    CompatibleUnits (atoms (n := 2) (second U)) 1 rfl (ClassOf (D₂ U)) ↔
      CompatibleUnits U.two 1 rfl U.rel2 :=
  point_pairs (n := 1) (L := U.two) (K := third U) (j' := by decide) (h := by decide)
    (F := D₁ U) k.rel₂

theorem mark₀ : UnitMarking (n := 3) (N := first U) (h := by decide) (D₀ U) :=
  point_marks (n := 2) (L := U.one) (K := second U) (j' := by decide) (h := by decide)
    (F := D₀ U) k.rel₁ (marks₀ U)

theorem identities : U.IdentityClasses :=
  ⟨point_units (n := 2) (L := U.one) (K := second U) (j' := by decide) (h := by decide)
    (F := D₀ U) k.rel₁ k.hom₁,
   point_units (n := 1) (L := U.two) (K := third U) (j' := by decide) (h := by decide)
    (F := D₁ U) k.rel₂ k.hom₂,
   point_units (n := 0) (L := U.three) (K := last U) (j' := by decide) (h := by decide)
    (F := D₂ U) k.rel₃ k.hom₃,
   Labels.Arrays.last_units (L := U.four) (h := by decide) k.hom₄⟩

end HomComparison

end FourNerve
end Native
end
end WeakUnits.Cells
