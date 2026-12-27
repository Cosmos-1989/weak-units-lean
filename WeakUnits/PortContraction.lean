module
public import WeakUnits.PortClassification
public import WeakUnits.TwoHoleContexts

@[expose] public section

/-! # Contracting the individual port connections of a named diagram -/
namespace WeakUnits.Rewriting
open Orders Line
namespace NamedRegions
variable {P : Rules} {A : Signature P.Edge} {D : Board P} {F : Fill A P.sig}
    {S : A.Box → D.Event → Prop} {c : D.Event → Option A.Box}
/-- Edges between distinct contracted vertices are computed directly
from the output and input ports of the original boxes. -/
def Contracted (S : A.Box → D.Event → Prop) (i j : Vertex S) :=
  i ≠ j ∧ ∃ x y, owner S x = i ∧ owner S y = j ∧ Connections.Feeds D.order D.steps x y

theorem contracted_eq (S : A.Box → D.Event → Prop) : Contracted S = Edge S := by
  have e : Connections.Feeds D.order D.steps = Planar.sliceWire (slice D.tile D.order) :=
    funext fun _ => funext fun _ => propext (Connections.feeds_iff D.plot)
  unfold Contracted Edge
  rw [e]

theorem port_criterion (h : F.Complete) (S : A.Box → D.Event → Prop) :
    (∃ s : Context P A, Realizes S F s ∧ ∀ t, Realizes S F t → t = s) ↔
      (∀ i, Nonempty (Occurrence D (F.insert i) (S i))) ∧ Disjoint S ∧
        ∀ i, ¬ Relation.TransGen (Contracted S) i i := by
  rw [contracted_eq]
  exact lemma_2_2 h S

end NamedRegions
end WeakUnits.Rewriting
