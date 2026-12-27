module
public import WeakUnits.PathObjectKan
public import WeakUnits.SmallKanDetection
public import WeakUnits.VerticalInclusion

@[expose] public section

/-! # Cylinder tests for fibrancy and simplicial weak equivalence -/

namespace WeakUnits.Pasting
open Theta (times)
open Track PathObject
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

/-- Homotopy extension from either end of a cylinder, for all inclusions. -/
def CylinderKan (X : Simp) : Prop :=
  ∀ {K : Simp} {U V : Sub K} (i : Fin 2) (u : Below U V), ExtendAt X i u

/-- Weak equivalences are detected by mapping into Kan complexes. -/
def WeakMap (f : Map X Y) : Prop :=
  ∀ {K}, CylinderKan K → HEquiv (Functions.pre f K)

theorem cylinder_iff (X : Simp) : CylinderKan X ↔ KanObject X := by
  refine ⟨fun h => PathObject.of_lifts (fun i {_ _ _} u => (lifts i u).mpr (h i u)),?_⟩
  intro h K U V i u
  apply (lifts i u).mp
  have k : TrivialFibration (ev X i) :=
    Skeleta.trivial_iff.mpr (fun n => (lifts i _).mpr ((test X).mp h i n))
  exact k u

theorem weakMap_iff (f : Map X Y) : WeakMap f ↔ KanTest f :=
  ⟨fun h {_} k => h ((cylinder_iff _).mpr k),fun h {_} k => h ((cylinder_iff _).mp k)⟩

theorem weakMap_detect {f : Map X Y} (x : CylinderKan X) (y : CylinderKan Y) :
    WeakMap f ↔ HEquiv f :=
  (weakMap_iff f).trans ⟨fun h =>
    h.detect ((cylinder_iff _).mp x) ((cylinder_iff _).mp y),KanTest.of_equiv⟩

end WeakUnits.Pasting
