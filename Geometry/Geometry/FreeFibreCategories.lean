module
public import Geometry.DimensionLabels
public import Geometry.SubdivisionCategories

@[expose] public section

/-! # True subdivisions, generators and the punctured category in an arbitrary free model -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

open Rewriting Labelled
namespace Universal
variable (X : FreeTower)

namespace Paths
variable (x : X.Arrow₁)

abbrev All := Labelled X.nerve₁ x
abbrev Proper := Punctured X.nerve₁ x

def objects : All X x ≃ Charts X.nerve₁ x := charts X.effective₁ x

def initial (h : X.genuine₁ x) : Limits.IsInitial (globe (X.nd₁ x h)) :=
  Labelled.initial (X.nd₁ x h) (X.rigid₁ x)

theorem admits (h : X.genuine₁ x) :
    Nonempty (Proper X x) ↔ ∀ i, X.t i ≠ x := by
  rw [← X.admits_cut₁ x h]
  exact ⟨fun ⟨p⟩ => ⟨⟨p.obj.data,p.property⟩⟩,fun ⟨p⟩ => ⟨⟨⟨p.val⟩,p.property⟩⟩⟩

theorem empty (h : X.genuine₁ x) :
    IsEmpty (Proper X x) ↔ ∃ i, X.t i = x := by
  simp only [← not_nonempty_iff,admits X x h,Classical.not_forall,not_not]

theorem proposition_4_3 (h : X.composite₁ x) :
    ContractibleSpace (classifying (Proper X x)) :=
  contractible_of_chart (puncturedIso (X.rigid₁ x))
    (realized_contractible (X.proposition_4_3_paths x h))

end Paths

namespace Planes
variable (x : X.Arrow₂)

abbrev All := Labelled X.nerve₂ x
abbrev Proper := Punctured X.nerve₂ x

def objects : All X x ≃ Charts X.nerve₂ x := charts X.effective₂ x

def initial (h : X.genuine₂ x) : Limits.IsInitial (globe (X.nd₂ x h)) :=
  Labelled.initial (X.nd₂ x h) (X.rigid₂ x)

theorem admits (h : X.genuine₂ x) :
    Nonempty (Proper X x) ↔ ∀ i, X.s i ≠ x := by
  rw [← X.admits_cut₂ x h]
  exact ⟨fun ⟨p⟩ => ⟨⟨p.obj.data,p.property⟩⟩,fun ⟨p⟩ => ⟨⟨⟨p.val⟩,p.property⟩⟩⟩

theorem empty (h : X.genuine₂ x) :
    IsEmpty (Proper X x) ↔ ∃ i, X.s i = x := by
  simp only [← not_nonempty_iff,admits X x h,Classical.not_forall,not_not]

theorem proposition_4_3 (h : X.composite₂ x) :
    ContractibleSpace (classifying (Proper X x)) :=
  contractible_of_chart (puncturedIso (X.rigid₂ x))
    (realized_contractible (X.proposition_4_3_plane x h))

end Planes

namespace Volumes
variable (x : X.Arrow₃)

abbrev All := Labelled X.nerve₃ x
abbrev Proper := Punctured X.nerve₃ x

def objects : All X x ≃ Charts X.nerve₃ x := charts X.effective₃ x

def initial (h : X.genuine₃ x) : Limits.IsInitial (globe (X.nd₃ x h)) :=
  Labelled.initial (X.nd₃ x h) (X.rigid₃ x)

theorem admits (h : X.genuine₃ x) :
    Nonempty (Proper X x) ↔ ∀ i, X.u i ≠ x := by
  rw [← X.admits_cut₃ x h]
  exact ⟨fun ⟨p⟩ => ⟨⟨p.obj.data,p.property⟩⟩,fun ⟨p⟩ => ⟨⟨⟨p.val⟩,p.property⟩⟩⟩

theorem empty (h : X.genuine₃ x) :
    IsEmpty (Proper X x) ↔ ∃ i, X.u i = x := by
  simp only [← not_nonempty_iff,admits X x h,Classical.not_forall,not_not]

theorem proposition_4_3 (h : X.composite₃ x) :
    ContractibleSpace (classifying (Proper X x)) :=
  contractible_of_chart (puncturedIso (X.rigid₃ x))
    (realized_contractible (X.proposition_4_3_space x h))

end Volumes

end Universal

end
end WeakUnits.Geometry.Subdivision
