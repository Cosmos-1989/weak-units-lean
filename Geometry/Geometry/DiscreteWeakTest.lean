module
public import Geometry.MappingClassNaturality
public import Geometry.SmallWeakMaps

@[expose] public section

/-! # Equivalent weak and spherical tests for the component projection -/

namespace WeakUnits.Geometry.Small
open CategoryTheory Opposite
open scoped Simplicial
open SSet
noncomputable section
variable {K L M : SSet.{0}} {X Y : Pasting.Simp} {n k : ℕ}

open MonoidalClosed

theorem discrete_kan (D : Type) : KanComplex (discrete D) :=
  kan_iff.mpr (Pasting.discrete_kan _)

theorem zero_kan (h : ZeroType K) : KanComplex K :=
  kan_iff.mpr (Pasting.Truncated.kan_object ((zero_iff _).mp h))

theorem zero_projection (k : KanComplex K) :
    ZeroType K ↔ weak (projection K) := by
  rw [weak_between _ k (discrete_kan _),equivalence]
  constructor
  · intro h
    exact Pasting.HEquiv.of_trivial ((trivial_iff _).mp h)
  intro h
  exact (zero_iff _).mpr (Pasting.Truncated.pull (kan_iff.mp k) h
    (Pasting.discrete_truncated _))

def OnMaps (L : SSet.{0}) : Prop :=
  ∀ K : SSet.{0}, Trivial (internalClass K L)

theorem maps_test (k : KanComplex L) : ZeroType L ↔ OnMaps L := by
  refine ⟨fun h K => internal_trivial K h,fun h => (zero_iff _).mpr ?_⟩
  have q : Pasting.Truncated (Pasting.functions (Pasting.discrete Unit) (fromSet L)) := by
    have t : ZeroType ((ihom (discrete Unit)).obj L) :=
      (zero_iff _).mpr (Pasting.TrivialFibration.truncated (p := extract (internalClass _ _))
        ((trivial_iff _).mp (h (discrete Unit))))
    apply Pasting.Truncated.pull (Pasting.Functions.object (kan_iff.mp k))
      (equivalence.mp (iso (internal (discrete Unit) L)))
    exact (zero_iff _).mp t
  apply (Pasting.truncated_iff_spheres (kan_iff.mp k)).mpr
  intro n f
  let a : Pasting.Map (fromSet L) (Pasting.functions (Pasting.discrete Unit) (fromSet L)) :=
    { app := fun x => ⟨fun t => (fromSet L).act t.2 x,fun u t => ((fromSet L).comp u t.2 x).symm⟩
      natural := fun u x => Pasting.Map.ext fun t => (fromSet L).comp t.2 u x }
  obtain ⟨p,b⟩ := q.spheres n (f.thenMap a)
  let e := Theta.DiscreteTarget.atPoint (X := Pasting.discrete Unit) (Y := fromSet L) ()
  have s : a.thenMap e = Pasting.identity (fromSet L) :=
    Pasting.Map.ext fun x => (fromSet L).ident x
  have w := b.post e
  refine ⟨e.app p,?_⟩
  have t : (f.thenMap a).thenMap e = f := congrArg (fun r => Pasting.Map.thenMap f r) s
  rw [t] at w
  exact w.trans (.of_eq (Pasting.Map.ext fun x => e.natural (Pasting.Arrow.drop _) p))

theorem sphere_projection (k : KanComplex K) : Spherical K ↔ weak (projection K) :=
  (zero_spheres k).symm.trans (zero_projection k)

end
end WeakUnits.Geometry.Small
