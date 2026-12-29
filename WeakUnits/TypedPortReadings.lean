module
public import WeakUnits.ManyObjectContexts

@[expose] public section

/-! # Object labels at every occurrence in every reading of the same ports -/

namespace WeakUnits.Rewriting
namespace PortContexts
variable {P : Rules} {A : Signature P.Edge} {E : Type}
    {G : Incidence P.Edge} {i j : G.Obj}

open Connections

theorem paired {p : List E} {l : History P} {name : E → P.Box}
    (h : l.map Step.rule = p.map name) {e : E} {s : Step P}
    (u : (e,s) ∈ p.zip l) : s.rule = name e := by
  induction p generalizing l with
  | nil => cases u
  | cons i p ih =>
    cases l with
    | nil => simp at u
    | cons a l =>
      obtain ⟨x,y⟩ := List.cons.inj h
      rcases List.mem_cons.mp u with v|w
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj v
        exact x
      · exact ih y w

theorem forced {l : History P} (k : G.Legal P.sig) :
    ∃ a b : P.Box → G.Obj,
      (∀ r, G.Walk (a r) (P.input r) (b r) ∧ G.Walk (a r) (P.output r) (b r)) ∧
      ∀ {x y : Word P} (p : List E) (name : E → P.Box) (q : List E) (m : History P),
        G.Walk i x j → Recorded x y l p name q m →
          Typed G i j m ∧ ∀ e s, (e,s) ∈ q.zip m → At G i j s (a (name e)) (b (name e)) := by
  obtain ⟨a,h⟩ := Classical.skolem.mp k
  obtain ⟨b,h⟩ := Classical.skolem.mp h
  refine ⟨a,b,h,?_⟩
  intro x y p name q m w r
  have v := (check k.sides r.2.1 w).2
  refine ⟨v,?_⟩
  intro e s u
  obtain ⟨c,d,t,_⟩ := v s (List.of_mem_zip u).2
  rw [← paired r.2.2.1 u]
  obtain ⟨rfl,rfl⟩ := t.2.1.endpoints (h s.rule).1 (P.positive _)
  exact t

theorem unique_names {p q : Fin n → E}
    (h : (List.finRange n).map p = (List.finRange n).map q) : p = q :=
  funext fun i => List.map_inj_left.mp h i (List.mem_finRange i)

end PortContexts
end WeakUnits.Rewriting
