module
public import WeakUnits.WalkAtPorts

@[expose] public section

/-! # The two endpoint objects of each named hole are forced -/

namespace WeakUnits.Rewriting
namespace PortContexts
variable {P : Rules} {A : Signature P.Edge} {E : Type}
    {G : Incidence P.Edge} {i j : G.Obj}

theorem induced (k : G.Legal P.sig) (F : Fill A P.sig) : Preserves G A := by
  intro b x y
  rw [← F.src b,← F.dst b]
  exact (F.insert b).runs.walk k x y

theorem at_slots (k : G.Legal P.sig) (F : Fill A P.sig) : Preserves G (slots P A) := by
  rintro (b|b)
  · exact induced k F b
  · exact k.sides b

theorem legal_holes {l : History (slots P A).rules} (t : Typed (P := (slots P A).rules) G i j l) (w : Linear l) :
    G.Legal A := by
  intro b
  obtain ⟨s,u,e⟩ := holes_mem.mp (w.2 b)
  obtain ⟨x,y,h,_⟩ := t s u
  have a := h.2.1
  have d := h.2.2.1
  rw [e] at a d
  exact ⟨x,y,a,d⟩

theorem endpoints_of_hole (k : G.Legal A) (b : A.Box) :
    ∃ x y, G.Walk x (A.input b) y ∧ G.Walk x (A.output b) y ∧
      ∀ c d, G.Walk c (A.input b) d ∨ G.Walk c (A.output b) d → c = x ∧ d = y := by
  obtain ⟨x,y,v,w⟩ := k b
  refine ⟨x,y,v,w,?_⟩
  rintro _ _ (h|h)
  · exact h.endpoints v (A.positive _)
  · exact h.endpoints w (A.coPositive _)

theorem every_order (k : G.Legal P.sig) {x y : Word P} {l : History P}
    (r : Run x l y) (w : G.Walk i x j) :
    G.Walk i y j ∧ ∀ m, Exchange l m → Run x m y ∧ Typed G i j m :=
  ⟨(r.walk k _ _).mp w,fun _ e => ⟨e.preserves.mp r,
    (check k.sides (e.preserves.mp r) w).2⟩⟩

end PortContexts
end WeakUnits.Rewriting
