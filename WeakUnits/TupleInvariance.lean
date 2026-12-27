module
public import WeakUnits.GraphProjections
public import WeakUnits.FibrantTuples

@[expose] public section

/-! # Vertical homotopy equivalences preserve all strict tuple fibres between fibrant diagrams -/

namespace WeakUnits.Rezk.Kan.TupleFrame
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{1} n} {X Y : Space.{1} (n+1)} {f : Hom X Y} {a : Tuple X m}

open GraphFactor

/-- All factorizations use the very same tuple in the graph resolution.
In particular no vertical path or replacement of the endpoints is required. -/
theorem graph_tuple (h : Fibrant X) (k : Fibrant Y) (d : Invertible f) (a : Tuple X m) :
    Trivial (fibreNat (left f) (fun i => (GraphFactor.insert f).app (a i))) ∧
    Trivial (fibreNat (right f) (fun i => (GraphFactor.insert f).app (a i))) := by
  obtain ⟨s,t⟩ := projections h k d
  exact ⟨trivial_tuple s _,trivial_tuple t _⟩

theorem invertible_tuple (h : Fibrant X) (k : Fibrant Y) (d : Invertible f) (a : Tuple X m) :
    Invertible (fibreNat f a) := by
  obtain ⟨s,t⟩ := graph_tuple h k d a
  have e : Invertible (fibreNat (GraphFactor.insert f) a) :=
    s.invertible.cancel_right (Invertible.id _)
  exact e.comp t.invertible

theorem level_tuple (h : Fibrant X) (k : Fibrant Y) (d : ∀ m, Invertible (Rows.level f m))
    (a : Tuple X m) : Invertible (fibreNat f a) :=
  invertible_tuple h k (invertible_of_layers h k d) a

end
end WeakUnits.Rezk.Kan.TupleFrame
