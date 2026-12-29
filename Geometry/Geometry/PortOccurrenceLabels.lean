module
public import Geometry.PortOccurrenceOrder

@[expose] public section

/-! # A fixed object boundary for every event in every linear extension -/

namespace WeakUnits.Geometry.Occurrence.Plane
open Words Cutting Rewriting Rewriting.Connections Rewriting.PortContexts
noncomputable section
variable {P : Rules} {Z : Three P} {C : Computad Z} {x y : C.graph.Obj}

variable (p : C.Two x y)
abbrev Index := (planeBook P).E p.val
abbrev lab (i : Index p) : P.Box := ((drawing p.val).tile i).rule

theorem input_walk : C.graph.Walk x (drawing p.val).path.src y := by
  change C.graph.Walk x (drawing p.val).state.src y
  rw [drawn]
  exact p.property

theorem planar_iff (r : Extension (planeBook P) p.val) (l : History P) :
    (planar p r).val = l ↔ Reading (drawing p.val) (word r.val) l := by
  rw [← recorded]
  refine ⟨fun h => h ▸ realized r,fun h => ?_⟩
  exact ((planeBook P).D p.val).actual (realized r) h

theorem positions :
    ∃ u v : Index p → C.graph.Obj,
      (∀ i, C.graph.Walk (u i) (P.input (lab p i)) (v i) ∧
        C.graph.Walk (u i) (P.output (lab p i)) (v i)) ∧
      ∀ r : Extension (planeBook P) p.val, let l := (planar p r).val
        Typed C.graph x y l ∧ ∀ i s, (i,s) ∈ (word r.val).zip l →
          s.rule = lab p i ∧ At C.graph x y s (u i) (v i) := by
  obtain ⟨a,b,h,k⟩ := forced (E := Index p) (l := (drawing p.val).steps)
    (i := x) (j := y) C.low
  refine ⟨a ∘ lab p,b ∘ lab p,fun i => h _,fun r => ?_⟩
  have g := (planar_iff p r _).mp rfl
  obtain ⟨t,m⟩ := k _ (lab p) _ _ (input_walk p) ⟨g.perm,g.run,g.rules,g.wires⟩
  exact ⟨t,fun i s w => ⟨paired g.rules w,m i s w⟩⟩

end
end WeakUnits.Geometry.Occurrence.Plane
