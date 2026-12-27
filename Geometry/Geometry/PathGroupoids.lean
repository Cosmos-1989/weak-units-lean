module
public import Geometry.LargeHomotopies
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

@[expose] public section

/-! # Components and fundamental groupoids along simplicial homotopy equivalences -/

namespace WeakUnits.Geometry.Large
open CategoryTheory Opposite SSet
open scoped Simplicial
noncomputable section
variable {K L : SSet.{1}} {f g : K ⟶ L}

theorem Path.components (e : Path f g) (x : π₀ K) : mapπ₀ f x = mapπ₀ g x := by
  induction e with
  | rel _ _ h =>
    induction x with
    | mk v => exact π₀.sound (Edge.ofSimplicialObjectHomotopy h.some.toSimplicialObjectHomotopy v)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih j => exact ih.trans j

theorem Path.groupoid (e : Path f g) :
    Nonempty (mapFundamentalGroupoid f ≅ mapFundamentalGroupoid g) := by
  induction e with
  | rel _ _ h => exact ⟨congrMapFundamentalGroupoid h.some⟩
  | refl _ => exact ⟨Iso.refl _⟩
  | symm _ _ _ ih => exact ⟨ih.some.symm⟩
  | trans _ _ _ _ _ ih j => exact ⟨ih.some ≪≫ j.some⟩

theorem IsHomotopyEquivalence.components (d : IsHomotopyEquivalence f) :
    Function.Bijective (mapπ₀ f) := by
  obtain ⟨s,l,r⟩ := d
  exact Function.bijective_iff_has_inverse.mpr ⟨mapπ₀ s,fun x => by
    simpa using (l.components x).symm,fun x => by simpa using (r.components x).symm⟩

theorem Path.unit {s : L ⟶ K} (h : Path (𝟙 K) (f ≫ s)) :
    Nonempty (𝟭 (FundamentalGroupoid K) ≅ mapFundamentalGroupoid f ⋙ mapFundamentalGroupoid s) :=
  ⟨(eqToIso (Truncated.mapFundamentalGroupoid_id ((truncation 2).obj K)).symm) ≪≫
    h.groupoid.some ≪≫
    eqToIso (Truncated.mapFundamentalGroupoid_comp ((truncation 2).map f)
      ((truncation 2).map s))⟩

theorem IsHomotopyEquivalence.groupoid (d : IsHomotopyEquivalence f) :
    (mapFundamentalGroupoid f).IsEquivalence := by
  obtain ⟨s,l,r⟩ := d
  exact Functor.IsEquivalence.mk' (mapFundamentalGroupoid s) l.unit.some r.unit.some.symm

end
end WeakUnits.Geometry.Large
