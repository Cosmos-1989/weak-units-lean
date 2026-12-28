module
public import WeakUnits.SphericalExtension

@[expose] public section

/-! # Zero truncation detected by all positive-dimensional simplicial spheres -/

namespace WeakUnits.Pasting
open Theta.DiscreteTarget (point bare)
open Fillers (terminate basepoint)
open Skeleta
noncomputable section
variable {K L X Y : Simp} {n : Nat}

/-- All maps from the standard sphere of dimension n+1 are freely null. -/
def SphericalZero (X : Simp) :=
  ∀ n : Nat, ∀ f : Map (boundary (n+2)).toSimp X, FreelyNull f

theorem Truncated.maps {f g : Map K X} (h : Truncated X)
    (e : ∀ v : K.obj 0, X.cls (f.app v) = X.cls (g.app v)) :
    Homotopic f g := by
  have a : f.thenMap X.quotient = g.thenMap X.quotient := by
    refine Map.ext fun s => ?_
    change X.cls (X.act (Arrow.pick 0) (f.app s)) = X.cls (X.act (Arrow.pick 0) (g.app s))
    rw [← f.natural,← g.natural]
    exact e _
  obtain ⟨p,t,_⟩ := HEquiv.of_trivial h
  exact (t.symm.pre f).trans ((Homotopic.of_eq
    (congrArg (fun q => Map.thenMap q p) a)).trans (t.pre g))

theorem Truncated.spheres (h : Truncated X) : SphericalZero X := by
  intro n f
  have d : 2 ≤ n+2 := by omega
  let v : (boundary (n+2)).toSimp.obj 0 :=
    ⟨Arrow.pick 0,on_boundary 2 (n+2) d (by decide) _ trivial⟩
  refine ⟨f.app v,h.maps ?_⟩
  intro t
  change X.cls (f.app t) = X.cls (X.constant (f.app v) 0)
  rw [X.constant_zero,← X.quotient_zero,← X.quotient_zero (f.app v)]
  exact constant_on_boundary d (f.onSub.post X.quotient) t.val t.property

theorem SphericalZero.boundary (k : KanObject X) (h : SphericalZero X) :
    FillAbove 2 X := by
  intro n d f
  obtain ⟨r,rfl⟩ : ∃ r, n = r + 2 := ⟨n-2,by omega⟩
  exact FreelyNull.fill (f := f) (h r f.asMap) k

theorem truncated_iff_spheres (k : KanObject X) :
    Truncated X ↔ SphericalZero X :=
  ⟨Truncated.spheres, fun h => (Skeleta.zero_iff k).mpr (h.boundary k)⟩

end
end WeakUnits.Pasting
