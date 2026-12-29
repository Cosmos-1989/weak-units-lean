module
public import Geometry.TypedCutTheorem

@[expose] public section

/-! # Contracting the partial order and contracting the individual wires give the same reachability -/

namespace WeakUnits.Geometry.Occurrence.Plane
open Words Cutting Rewriting Rewriting.Connections Rewriting.PortContexts
noncomputable section
variable {P : Rules} {Z : Three P} {C : Computad Z} {x y : C.graph.Obj}

open Rewriting.NamedRegions
variable (p : C.Two x y) {A : Signature P.Edge}
  (S : A.Box → (drawing p.val).Event → Prop)

def between (u v : Vertex S) :=
  u ≠ v ∧ ∃ i j : Events (planeBook P) p.val, owner S i.name = u ∧ owner S j.name = v ∧ i < j

theorem project {i j : Index p}
    (h : Relation.TransGen (Feeds (drawing p.val).order (drawing p.val).steps) i j) :
    owner S i = owner S j ∨ Relation.TransGen (Contracted S) (owner S i) (owner S j) := by
  induction h with
  | @single v t =>
    by_cases e : owner S i = owner S v
    · exact .inl e
    exact .inr (.single ⟨e,i,v,rfl,rfl,t⟩)
  | @tail v w _ t ih =>
    by_cases e : owner S v = owner S w
    · rw [← e]; exact ih
    have g : Contracted S (owner S v) (owner S w) := ⟨e,v,w,rfl,rfl,t⟩
    rcases ih with a|a
    · rw [a]; exact .inr (.single g)
    exact .inr (.tail a g)

theorem reach (u v : Vertex S) :
    Relation.TransGen (between p S) u v ↔ Relation.TransGen (Edge S) u v := by
  rw [← contracted_eq S]
  constructor
  · have lift {s t : Vertex S} (h : between p S s t) : Relation.TransGen (Contracted S) s t := by
      obtain ⟨e,i,j,rfl,rfl,k⟩ := h
      exact (project p S ((less i j).mp k)).resolve_left e
    intro h
    induction h with
    | single k => exact lift k
    | tail _ k ih => exact ih.trans (lift k)
  have lift {s t : Vertex S} (h : Contracted S s t) : between p S s t := by
    obtain ⟨e,i,j,rfl,rfl,k⟩ := h
    exact ⟨e,⟨i⟩,⟨j⟩,rfl,rfl,(less _ _).mpr (.single k)⟩
  intro h
  induction h with
  | single k => exact .single (lift k)
  | tail _ k ih => exact .tail ih (lift k)

end
end WeakUnits.Geometry.Occurrence.Plane
