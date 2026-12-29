module
public import WeakUnits.TypedPortTheorem
public import WeakUnits.WalkComputad

@[expose] public section

/-! # Typed contexts and filling across arbitrary words of composable edges -/

namespace WeakUnits.Rewriting
namespace PortContexts
variable {P : Rules} {A : Signature P.Edge} {E : Type}
    {G : Incidence P.Edge} {i j : G.Obj}

open NamedRegions
noncomputable section

/-- A based context has object labels on both sides of each hole.
The ambient words can be empty. Their endpoint objects are retained. -/
structure Based (G : Incidence P.Edge) (i j : G.Obj) (A : Signature P.Edge) where
  raw : Context P A
  holes : G.Legal A
  input : G.Walk i raw.cell.src j
  output : G.Walk i raw.cell.dst j

variable {D : Board P} {F : Fill A P.sig} {S : A.Box → D.Event → Prop}

theorem Based.ext {x y : Based G i j A} (e : x.raw = y.raw) : x = y := by
  cases x
  cases y
  cases e
  rfl

theorem realize_based (k : G.Legal P.sig) (w : G.Walk i D.path.src j)
    {s : Context P A} (h : Realizes S F s) :
    ∃ t : Based G i j A, t.raw = s := by
  obtain ⟨v,r,rfl⟩ := s.rep
  have e := legal_context k w ((witness_iff r).mpr h)
  exact ⟨⟨Context.ofPath v r,e.2.2.2.2.1,e.2.2.1,e.2.2.2.1⟩,rfl⟩

theorem Based.rep (s : Based G i j A) (k : G.Legal P.sig)
    (v : Path (slots P A).rules) (e : s.raw.cell = Cell.ofPath v) :
    Linear v.steps ∧ Typed (P := (slots P A).rules) G i j v.steps := by
  have h : G.Legal (slots P A).rules.sig := by
    rintro (x|x)
    · exact s.holes x
    · exact k x
  have w := s.input
  rw [e] at w
  exact ⟨Context.linear e,(check (P := (slots P A).rules) h.sides v.runs w).2⟩

theorem fill_boundary (s : Context P A) (F : Fill A P.sig) :
    (s.fill F).src = s.cell.src ∧ (s.fill F).dst = s.cell.dst := by
  obtain ⟨v,h⟩ := s.cell.rep
  rw [Context.fill,h,Fill.act_mk]
  exact ⟨rfl,rfl⟩

def Based.fill {Z : Three P} (C : Computad Z) {i j : C.graph.Obj}
    (s : Based C.graph i j A) (F : Fill A P.sig) : C.Two i j :=
  ⟨s.raw.fill F,(fill_boundary s.raw F).1.symm ▸ s.input⟩

end

end PortContexts
end WeakUnits.Rewriting
