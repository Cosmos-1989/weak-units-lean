module
public import WeakUnits.ForcedBoundary

@[expose] public section

/-! # Object incidence is determined by the filled history and the named ports -/

namespace WeakUnits.Rewriting
namespace PortContexts
variable {P : Rules} {A : Signature P.Edge} {E : Type}
    {G : Incidence P.Edge} {i j : G.Obj}

variable {v : Path P} {p : List E} {name : E → P.Box} {F : Fill A P.sig}
    {S : A.Box → E → Prop} {s : Path (slots P A).rules}

theorem Witness.output (t : Witness v p name F S s) : s.dst = v.dst := by
  obtain ⟨_,e,q,c,a,_⟩ := t
  have r := a.2.1
  rw [portions,← e] at r
  exact (F.plug.run s.runs).dst_eq r

/-- Every representation of the context is a composable history
with the original endpoints. Every other filling has the same external
boundary. No object labels for the holes are assumed. -/
theorem legal_context (k : G.Legal P.sig) (w : G.Walk i v.src j)
    (t : Witness v p name F S s) :
    s.src = v.src ∧ s.dst = v.dst ∧ G.Walk i s.src j ∧ G.Walk i s.dst j ∧ G.Legal A ∧
    (∀ b : A.Box, ∃ x y, G.Walk x (A.input b) y ∧ G.Walk x (A.output b) y ∧
      ∀ c d, G.Walk c (A.input b) d ∨ G.Walk c (A.output b) d → c = x ∧ d = y) ∧
    ∀ l, Exchange s.steps l →
      Typed (P := (slots P A).rules) G i j l ∧
      ∀ H : Fill A P.sig,
        Run v.src (l.flatMap (portion H)) v.dst ∧ Typed G i j (l.flatMap (portion H)) := by
  have x := t.2.1
  have y := t.output
  have u : G.Walk i s.src j := x.symm ▸ w
  have r := check (P := (slots P A).rules) (at_slots k F) s.runs u
  have a := legal_holes r.2 t.1
  refine ⟨x,y,u,r.1,a,endpoints_of_hole a,?_⟩
  intro l e
  have h := e.preserves.mp s.runs
  refine ⟨(check (P := (slots P A).rules) (at_slots k F) h u).2,?_⟩
  intro H
  rw [portions,← x,← y]
  exact ⟨H.plug.run h,(check k.sides (H.plug.run h) u).2⟩

end PortContexts
end WeakUnits.Rewriting
