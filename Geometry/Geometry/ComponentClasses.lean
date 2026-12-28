module
public import Geometry.InternalComponents

@[expose] public section

/-! # Computing the components of the internal hom with a zero-truncated target -/

namespace WeakUnits.Geometry.Small
open CategoryTheory Opposite
open scoped Simplicial
open SSet
noncomputable section
variable {K L M : SSet.{0}} {X Y : Pasting.Simp} {n k : ℕ}

open MonoidalClosed
variable {D : Type}

def discreteClasses (f : K ⟶ discrete D) (h : Trivial f) : π₀ K ≃ D :=
  (components K).symm.trans (Equiv.ofBijective (Pasting.Map.descend (extract f))
    (Pasting.TrivialFibration.bijective (p := extract f) ((trivial_iff f).mp h)))

theorem discreteClasses_mk (f : K ⟶ discrete D) (h : Trivial f) (x : K _⦋0⦌) :
    discreteClasses f h (π₀.mk (X := K) x) = f.app (op ⦋0⦌) x := rfl

def mapsEquiv (K : SSet.{0}) (h : ZeroType L) :
    π₀ ((ihom K).obj L) ≃ (π₀ K → π₀ L) :=
  discreteClasses (internalClass K L) (internal_trivial _ h)

theorem mapsEquiv_mk (h : ZeroType L) (f : K ⟶ L) :
    mapsEquiv K h (π₀.mk (X := (ihom K).obj L) (represented f)) = mapπ₀ f :=
  (discreteClasses_mk _ (internal_trivial K h) (represented f)).trans (internal_vertex f)

theorem mapsEquiv_path (h : ZeroType L) (f g : K ⟶ L) :
    π₀.mk (X := (ihom K).obj L) (represented f) = π₀.mk (X := (ihom K).obj L) (represented g) ↔
      Large.Path f g := by
  rw [constant_components h,← mapsEquiv_mk h f,← mapsEquiv_mk h g]
  exact (mapsEquiv K h).injective.eq_iff.symm

end
end WeakUnits.Geometry.Small
