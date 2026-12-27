module
public import WeakUnits.PortContexts

@[expose] public section

/-! # Equivalence of port witnesses and ordinary named contexts -/

namespace WeakUnits.Rewriting
namespace PortContexts

variable {P : Rules} {A : Signature P.Edge} {E : Type}

open Orders NamedRegions

variable {D : Board P} {F : Fill A P.sig} {S : A.Box → D.Event → Prop}
    {s : Path (slots P A).rules}

def label (D : Board P) (e : D.Event) := (D.tile e).rule

theorem witness_iff (u : Linear s.steps) :
    Witness D.path D.order (label D) F S s ↔ Realizes S F (Context.ofPath s u) := by
  constructor
  · rintro ⟨_,e,q,c,rec,t,a⟩
    rw [portions] at rec
    rw [coloured] at t
    have m : Connections.Reading D q (F.plug.expand s.steps) :=
      ⟨rec.1,rec.2.1,rec.2.2.1,rec.2.2.2⟩
    exact ⟨c,Context.placed_iff.mpr
      ⟨e,q,(Connections.linear_iff D).mp m.linear,m.plotted.1,t⟩,a⟩
  rintro ⟨c,g,a⟩
  obtain ⟨e,q,r,h⟩ := Context.placed_iff.mp g
  refine ⟨u,e,q,c,?_,?_,a⟩
  · rw [portions]
    exact ⟨r.perm,h.plot.run,Connections.labels h.plot,
      Connections.labelled D.plot h.plot (slices r)⟩
  rw [coloured]
  exact h.tag

theorem exists_iff :
    (∃ s, Witness D.path D.order (label D) F S s) ↔
    ∃ t, Realizes S F t := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨_,(witness_iff h.1).mp h⟩
  rintro ⟨t,h⟩
  obtain ⟨q,u,rfl⟩ := t.rep
  exact ⟨q,(witness_iff u).mpr h⟩

theorem unique_iff (h : F.Complete) :
    Unique D.path D.order (label D) F S ↔
      ∃ t, Realizes S F t ∧ ∀ r, Realizes S F r → r = t := by
  constructor
  · rintro ⟨s,g,_⟩
    have u := (witness_iff g.1).mp g
    exact ⟨_,u,fun _ f => Realizes.unique h f u⟩
  rintro ⟨t,g,n⟩
  obtain ⟨q,u,rfl⟩ := t.rep
  refine ⟨q,(witness_iff u).mpr g,?_⟩
  intro r w
  have e := n _ ((witness_iff w.1).mp w)
  exact (Cell.eq.mp (congrArg Context.cell e)).2

end PortContexts
end WeakUnits.Rewriting
