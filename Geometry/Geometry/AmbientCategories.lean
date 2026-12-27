module
public import Geometry.FreeFibreCategories
public import WeakUnits.AmbientSubdivisions

@[expose] public section

/-! # All subdivision categories in the single ambient nerve, including identities -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

open Rewriting Labelled
namespace Universal
variable (X : FreeTower)

namespace Four
open Theta (Fibre)
open Theta.Dimension (degree heightOf)
variable (z : X.Top)

abbrev All := Labelled X.T z
abbrev Proper := Punctured X.T z

def objects : All X z ≃ Charts X.T z := charts X.effective₃_four z

theorem height (p : All X z) : heightOf 4 p.data.shape = degree X.T z :=
  X.shape_degree p.data

def point : All X z := ⟨Fibre.principalGlobe X.T z⟩

theorem size : (Theta.Support.thetaSystem 4).size (point X z).data.shape = degree X.T z :=
  Fibre.principal_size

def initial : Limits.IsInitial (point X z) := by
  refine Limits.IsInitial.ofUniqueHom (fun p => ?_) (fun _ _ => Labelled.unique (X.rigid z) _ _)
  have h : (point X z).data.Refines p.data := Fibre.first_globe X.effective₃_four p.data
  exact ⟨h.choose,h.choose_spec⟩

theorem deleted (p : All X z) : proper X.T z p ↔ p ≠ point X z := by
  apply not_congr
  exact (Fibre.globe_unique p.data).trans
    ⟨fun k => congrArg Labelled.mk k,fun k => congrArg Labelled.data k⟩

theorem thin {p q : All X z} (f g : p ⟶ q) : f = g := Labelled.unique (X.rigid z) _ _

theorem finite : Finite (All X z) := by
  obtain ⟨s,h⟩ := (X.all_finite z).finite
  apply Finite.of_surjective (fun i : Fin s.length => (⟨s.get i⟩ : All X z))
  rintro ⟨p⟩
  obtain ⟨i,e⟩ := List.mem_iff_get.mp (h p)
  exact ⟨i,congrArg Labelled.mk e⟩

theorem admits : Nonempty (Proper X z) ↔ ¬ X.basic z := by
  rw [← X.admits_cut z]
  exact ⟨fun ⟨p⟩ => ⟨⟨p.obj.data,p.property⟩⟩,fun ⟨p⟩ => ⟨⟨⟨p.val⟩,p.property⟩⟩⟩

theorem empty : IsEmpty (Proper X z) ↔ X.basic z := by
  rw [← not_nonempty_iff,admits,not_not]

theorem proposition_4_3 (h : ¬ X.basic z) :
    ContractibleSpace (classifying (Proper X z)) :=
  contractible_of_chart (puncturedIso (X.rigid z))
    (realized_contractible (X.proposition_4_3 z h))

end Four

end Universal

end
end WeakUnits.Geometry.Subdivision
