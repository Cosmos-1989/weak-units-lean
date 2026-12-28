module
public import WeakUnits.ZeroBoundary
public import WeakUnits.PositiveAdjustment
public import WeakUnits.FunctionFibrations
public import WeakUnits.SmallKanDetection
public import WeakUnits.AcyclicFibres

@[expose] public section

/-! # Turning a homotopy on a simplicial subobject into a strict extension -/

namespace WeakUnits.Pasting
open Theta.DiscreteTarget (point bare)
open Fillers (terminate basepoint)
open Skeleta
noncomputable section
variable {K L X Y : Simp} {n : Nat}

theorem extend_homotopic (k : KanObject X) (i : Map K L)
    (m : ∀ n, Function.Injective (@i.app n)) (f : Map K X) (g : Map L X)
    (h : Homotopic f (i.thenMap g)) : ∃ u : Map L X, i.thenMap u = f := by
  obtain ⟨z,e⟩ := Theta.Positive.Adjustment.move (p := Functions.pre i X)
    (Functions.kan k m) (x := point g) (y := point f) (Functions.mapPath h.symm)
  exact ⟨bare z,congrArg bare e⟩

/-- Nullity is expressed by a simplicial homotopy, with no prescribed basepoint. -/
def FreelyNull (f : Map K X) := ∃ x : X.obj 0, Homotopic f ((terminate K).thenMap (basepoint x))

theorem FreelyNull.extends_along {f : Map K X} (a : FreelyNull f) (k : KanObject X)
    (i : Map K L) (m : ∀ n, Function.Injective (@i.app n)) :
    ∃ u : Map L X, i.thenMap u = f := by
  obtain ⟨x,h⟩ := a
  exact extend_homotopic k i m f ((terminate L).thenMap (basepoint x)) h

theorem FreelyNull.fill {f : PartialMap (boundary n) X}
    (h : FreelyNull f.asMap) (k : KanObject X) :
    ∃ b : PartialMap (full (simplex n)) X, b.restr (attachBoundary n) = f := by
  obtain ⟨b,e⟩ := h.extends_along k (Below.embed (attachBoundary n)) (Below.one (attachBoundary n))
  exact ⟨b.onSub,congrArg Map.onSub e⟩

end
end WeakUnits.Pasting
