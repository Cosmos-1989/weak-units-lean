module
public import WeakUnits.TypedPlanes

@[expose] public section

/-! # The original arrow and the boundaries of all fresh substitutions -/

namespace WeakUnits.Rewriting
namespace PortContexts
variable {P : Rules} {A : Signature P.Edge} {E : Type}
    {G : Incidence P.Edge} {i j : G.Obj}

open Connections NamedRegions
variable {Z : Three P} {C : Computad Z} {x y : C.graph.Obj} {D : Board P}
   {F : Fill A P.sig} {S : A.Box → D.Event → Prop} {a : C.Two x y}

theorem replacements {s : Based C.graph x y A} (e : D.state = a.val)
    (w : Realizes S F s.raw) (H : Fill A P.sig) :
    C.input (Based.fill C s H) = C.input a ∧ C.output (Based.fill C s H) = C.output a := by
  have h := actual_fill (C := C) (s := s) e w
  rw [← h]
  exact ⟨Incidence.Arrow.ext rfl rfl ((fill_boundary s.raw H).1.trans
           (fill_boundary s.raw F).1.symm),
    Incidence.Arrow.ext rfl rfl ((fill_boundary s.raw H).2.trans
           (fill_boundary s.raw F).2.symm)⟩

theorem substitution (e : D.state = a.val) (h : F.Complete) :
    (∃ s : Based C.graph x y A, Realizes S F s.raw ∧ Based.fill C s F = a ∧
      (∀ H : Fill A P.sig, C.input (Based.fill C s H) = C.input a ∧
        C.output (Based.fill C s H) = C.output a) ∧
      ∀ t : Based C.graph x y A, Realizes S F t.raw → t = s) ↔
    (∀ r, Nonempty (Occurrence D (F.insert r) (S r))) ∧ Disjoint S ∧
        ∀ r, ¬ Relation.TransGen (Edge S) r r := by
  have g : C.graph.Walk x D.path.src y := by
    change C.graph.Walk x D.state.src y
    rw [e]
    exact a.property
  rw [← based_2_2 C.low g h]
  exact ⟨fun ⟨s,w,_,_,z⟩ => ⟨s,w,z⟩, fun ⟨s,w,u⟩ =>
    ⟨s,w,actual_fill (C := C) (s := s) e w,replacements (C := C) (s := s) e w,u⟩⟩

end PortContexts
end WeakUnits.Rewriting
