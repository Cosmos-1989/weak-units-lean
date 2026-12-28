module
public import Geometry.SmallKanComplex
public import Geometry.SmallZeroType
public import WeakUnits.SphericalTruncation

@[expose] public section

/-! # Simplicial spheres as boundaries of mathlib standard simplices -/

namespace WeakUnits.Geometry.Small
open CategoryTheory Opposite
open scoped Simplicial
open SSet
noncomputable section
variable {K L M : SSet.{0}} {X Y : Pasting.Simp} {n k : ℕ}

abbrev rim (n : ℕ) := Pasting.Skeleta.boundary n

theorem mem_rim (s : (Δ[n] : SSet.{0}) _⦋k⦌) :
    s ∈ (∂Δ[n]).obj (op ⦋k⦌) ↔ (rim n).has (decode s) := by
  rw [mem_boundary_iff_notMem_range]
  constructor
  · rintro ⟨j,h⟩ ⟨u,e⟩
    apply h
    exact ⟨⟨_,Nat.lt_succ_of_le (u.bound j.val (Nat.le_of_lt_succ j.isLt))⟩,
      Fin.ext (congrArg (fun t : Pasting.Arrow n n => t.atV j.val (Nat.le_of_lt_succ j.isLt)) e)⟩
  intro h
  obtain ⟨j,hj,e⟩ := Pasting.Skeleta.misses h
  refine ⟨⟨j,Nat.lt_succ_of_le hj⟩,?_⟩
  rintro ⟨a,p⟩
  exact e a.val (Nat.le_of_lt_succ a.isLt) (congrArg Fin.val p)

def disk (n : ℕ) : (Δ[n] : SSet.{0}) ≅ diagram (Pasting.simplex n) where
  hom := { app := fun _ => ↾decode
           naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  inv := { app := fun _ => ↾encode
           naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  hom_inv_id := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ encode_decode
  inv_hom_id := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

def sphere (n : ℕ) : (∂Δ[n] : SSet.{0}) ≅ diagram (rim n).toSimp where
  hom := { app := fun _ => ↾fun s => ⟨decode s.val,(mem_rim _).mp s.property⟩
           naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  inv := { app := fun _ => ↾fun s => ⟨encode s.val,(mem_rim _).mpr s.property⟩
           naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  hom_inv_id := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun s =>
    Subtype.ext (encode_decode s.val)
  inv_hom_id := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

theorem sphere_square (n : ℕ) :
    (∂Δ[n]).ι ≫ (disk n).hom = (sphere n).hom ≫ arrow (rim n).incl := by
  apply SSet.hom_ext
  intro
  exact ConcreteCategory.hom_ext _ _ fun _ => rfl

end
end WeakUnits.Geometry.Small
