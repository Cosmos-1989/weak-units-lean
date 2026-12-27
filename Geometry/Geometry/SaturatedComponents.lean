module
public import Geometry.EndpointSpace
public import Geometry.TruncatedSpaces
public import WeakUnits.SaturatedSquare

@[expose] public section

/-! # Realizing a union of components as a clopen subspace -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Pasting.ComponentsOf (Closed)
open SupportChart (through_face face)
namespace ComponentsOfSpace
variable {X Y : Pasting.Simp} {U : Pasting.Sub X} {n : ℕ}

def chosen (U : Pasting.Sub X) : Set (labels X) :=
  {c | ∃ v : X.obj 0, U.has v ∧ X.cls v = c}

theorem chosen_iff (k : Closed U) (s : X.obj n) :
    X.quotient.app s ∈ chosen U ↔ U.has s := by
  constructor
  · rintro ⟨v,h,t⟩
    exact k ((X.quotient_zero v).trans t) h
  intro h
  obtain ⟨v,e⟩ := X.quotient_onto 0 (X.quotient.app s)
  exact ⟨v,k e.symm h,(X.quotient_zero v).symm.trans e⟩

theorem simplex_iff (k : Closed U) (s : X.obj n) (p : Point n) :
    atSimplex X s p ∈ Set.range (realize U.incl) ↔ U.has s := by
  obtain ⟨m,f,q,d,h⟩ := supported p
  rw [through_face h d]
  exact ⟨k (X.quotient.natural _ s),U.stable _⟩

theorem image_eq (k : Closed U) :
    Set.range (realize U.incl) = label X ⁻¹' chosen U := by
  ext z
  obtain ⟨n,s,p,rfl⟩ := simplex_surjective z
  rw [simplex_iff k,Set.mem_preimage,value]
  exact (chosen_iff k s).symm

theorem clopen (k : Closed U) : IsClopen (Set.range (realize U.incl)) := by
  rw [image_eq k]
  exact (isClopen_discrete _).preimage (label X).continuous

def reached (f : Pasting.Map X Y) : Set (space Y) :=
  {y | ∃ x, Joined (realize f x) y}

theorem saturated_simplex (f : Pasting.Map X Y) (s : Y.obj n) (p : Point n) :
    atSimplex Y s p ∈ reached f ↔ f.saturation.has s := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨m,t,q,rfl⟩ := simplex_surjective x
    rw [joined_labels,atSimplex_map,value,value] at h
    exact ⟨_,(f.quotient_natural t).symm.trans h⟩
  intro h
  obtain ⟨x,e⟩ := Pasting.ComponentsOf.image_at h
  refine ⟨vertex X x,?_⟩
  rw [joined_labels,value]
  exact (congrArg (label Y) (atSimplex_map f x _)).trans ((at_vertex _).trans e)

theorem reached_eq (f : Pasting.Map X Y) :
    Set.range (realize f.saturation.incl) = reached f := by
  ext z
  obtain ⟨n,s,p,rfl⟩ := simplex_surjective z
  exact (simplex_iff (Pasting.ComponentsOf.saturated f) s p).trans (saturated_simplex f s p).symm

end ComponentsOfSpace

end
end WeakUnits.Geometry
