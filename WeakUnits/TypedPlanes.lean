module
public import WeakUnits.BasedContraction

@[expose] public section

/-! # The three planar lemmas for arrows of a many-object computad -/

namespace WeakUnits.Rewriting
namespace PortContexts
variable {P : Rules} {A : Signature P.Edge} {E : Type}
    {G : Incidence P.Edge} {i j : G.Obj}

open Connections NamedRegions
variable {Z : Three P} {C : Computad Z} {x y : C.graph.Obj}

def Presents (a : C.Two x y) (u : Word P) (l : History P) : Prop :=
  ∃ p : Path P, a.val = Cell.ofPath p ∧ p.src = u ∧ p.steps = l

theorem based_2_1 (a : C.Two x y) :
    ∃ D : Board P, D.state = a.val ∧ Classification D ∧
      C.graph.Walk x D.path.src y ∧ C.graph.Walk x D.path.dst y ∧
      (∀ l, Presents (C := C) a D.path.src l ↔ Exchange D.steps l) ∧
      (∀ q, Connections.Linear D q ↔ ∃ l,
        Reading D q l ∧ Typed C.graph x y l ∧ Presents (C := C) a D.path.src l ∧
          ∀ r, Reading D q r → r = l) := by
  obtain ⟨D,e⟩ := Board.exists_state a.val
  have w : C.graph.Walk x D.path.src y := by
    change C.graph.Walk x D.state.src y
    rw [e]
    exact a.property
  have h := classify D
  have t (l : History P) : Presents (C := C) a D.path.src l ↔ Exchange D.steps l := by
    constructor
    · rintro ⟨p,u,_,rfl⟩
      exact ((h.equality p).mp (e.trans u)).2
    intro v
    let p : Path P := ⟨D.path.src,D.path.dst,l,v.preserves.mp D.path.runs⟩
    exact ⟨p,e.symm.trans ((h.equality p).mpr ⟨rfl,v⟩),rfl,rfl⟩
  refine ⟨D,e,h,w,(D.path.runs.walk C.low _ _).mp w,t,fun q => ?_⟩
  refine ⟨fun l => ?_,fun ⟨_,k,_⟩ => k.linear⟩
  obtain ⟨m,r,u⟩ := (h.extensions q).mp l
  exact ⟨m,r,(check C.low.sides r.run w).2,(t _).mpr r.plotted.2,u⟩

theorem actual_fill {D : Board P} {a : C.Two x y} (e : D.state = a.val)
    {F : Fill A P.sig} {S : A.Box → D.Event → Prop}
    {s : Based C.graph x y A} (w : Realizes S F s.raw) :
    Based.fill C s F = a := by
  obtain ⟨_,b,_⟩ := w
  exact Subtype.ext (b.state.trans e)

end PortContexts
end WeakUnits.Rewriting
