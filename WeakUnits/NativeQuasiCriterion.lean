module
public import WeakUnits.NativeFourMarks

@[expose] public section

/-! # The intrinsic four-layer criterion for the marking and realization tests -/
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

include k

theorem paired (m : Coherent U) :
    ProductMarks (D₁ U) ∧ ProductMarks (D₂ U) ∧ ProductMarks (D₃ U) ∧ ProductMarks (D₄ U) := by
  have p₄ : ProductMarks (D₄ U) := Labels.Arrays.empty_products (D₄ U)
  have p₃ : ProductMarks (D₃ U) := up_products (mark₃ U) p₄ ((pair₃ U).mpr m.inFour)
  have p₂ : ProductMarks (D₂ U) := up_products k.mark₂ p₃ (k.pair₂.mpr m.inThree)
  have p₁ : ProductMarks (D₁ U) := up_products k.mark₁ p₂ (k.pair₁.mpr m.inTwo)
  exact ⟨p₁,p₂,p₃,p₄⟩

theorem quasi (m : Coherent U) : QuasiUnital U := by
  obtain ⟨p₁,p₂,p₃,p₄⟩ := k.paired m
  have l₃ := layer_of_correct (basis (D₄ U)) k.hom₄ (high_marks p₄) (mark₃ U)
  have l₂ := layer_of_correct l₃.products k.hom₃ (high_marks p₃) k.mark₂
  have l₁ := layer_of_correct l₂.products k.hom₂ (high_marks p₂) k.mark₁
  exact ⟨l₃,l₂,l₁,layer_of_correct l₁.products k.hom₁ (high_marks p₁) k.mark₀⟩

end HomComparison

namespace QuasiUnital
variable (q : QuasiUnital U)
include q

theorem paired :
    ProductMarks (D₁ U) ∧ ProductMarks (D₂ U) ∧ ProductMarks (D₃ U) ∧ ProductMarks (D₄ U) := by
  have p₀ : ProductMarks (D₀ U) := fun p => False.elim p
  have p₁ : ProductMarks (D₁ U) := down_products p₀ q.level₀.closed
  have p₂ : ProductMarks (D₂ U) := down_products p₁ q.level₁.closed
  have p₃ : ProductMarks (D₃ U) := down_products p₂ q.level₂.closed
  exact ⟨p₁,p₂,p₃,down_products p₃ q.level₃.closed⟩

theorem coherent : Coherent U := by
  obtain ⟨p₁,p₂,p₃,_⟩ := q.paired
  exact ⟨q.comparisons.identities,
    q.comparisons.pair₁.mp (atom_pairs q.level₁.marks p₁),
    q.comparisons.pair₂.mp (atom_pairs q.level₂.marks p₂),
    (HomComparison.pair₃ U).mp (atom_pairs q.level₃.marks p₃)⟩

end QuasiUnital

theorem recursive_criterion (U : Four.{0}) :
    QuasiUnital U ↔ Coherent U ∧ HomComparison U :=
  ⟨fun q => ⟨q.coherent,q.comparisons⟩,fun h => h.2.quasi h.1⟩

end FourNerve
end Native
end
end WeakUnits.Cells
