module
public import WeakUnits.PortFamilies

@[expose] public section

/-! # The contraction criterion and pairwise sufficiency on the numbered history -/

namespace WeakUnits.Rewriting
namespace PortContexts

variable {P : Rules} {A : Signature P.Edge} {E : Type}

open Orders NamedRegions

variable {D : Board P} {F : Fill A P.sig} {S : A.Box → D.Event → Prop}
    {s : Path (slots P A).rules}

theorem board_test (F : Fill A P.sig) (g : F.Complete) (S : A.Box → D.Event → Prop) :
    let v := D.path
    let p := D.order
    let name := label D
    ((∃ t, Witness v p name F S t) ↔ Unique v p name F S) ∧
    (Unique v p name F S ↔ Singles v p name F S ∧ Separated (A := A) p v.steps S) ∧
    (Unique v p name F S ↔ Singles v p name F S ∧ Pairs v p name F S) ∧
    (Unique v p name F S → ∀ (J : Type) (u : J → A.Box), Function.Injective u →
      Unique v p name (pick F u) (fun j => S (u j))) := by
  dsimp only
  have main : Unique D.path D.order (label D) F S ↔
      Singles D.path D.order (label D) F S ∧ Separated (A := A) D.order D.steps S := by
    rw [unique_iff g,port_criterion g,singles_iff g,separated_iff]
  refine ⟨?_,main,?_,?_⟩
  · rw [exists_iff,unique_iff g]
    exact ⟨fun ⟨t,w⟩ => ⟨t,w,fun _ k => Realizes.unique g k w⟩,fun ⟨t,w,_⟩ => ⟨t,w⟩⟩
  · exact ⟨fun h => ⟨(main.mp h).1,(pairs_iff g (main.mp h).1).mpr h⟩,
      fun ⟨s,t⟩ => (pairs_iff g s).mp t⟩
  intro h J u e
  obtain ⟨_,w,_⟩ := (unique_iff g).mp h
  exact (unique_iff (complete g u)).mpr (subfamily g w u e)

/-- Lemmas 2.2 and 2.3. Once the letters of a history are numbered,
test arbitrary prescribed supports by one-hole and two-hole substitutions.
No coordinates or auxiliary cells occur in this criterion. -/
theorem contexts (v : Path P) :
    let p := List.finRange v.steps.length
    ∃ name : Fin v.steps.length → P.Box, v.steps.map Step.rule = p.map name ∧
      ∀ {A : Signature P.Edge} (F : Fill A P.sig), F.Complete →
        ∀ S : A.Box → Fin v.steps.length → Prop,
        ((∃ t, Witness v p name F S t) ↔ Unique v p name F S) ∧
        (Unique v p name F S ↔ Singles v p name F S ∧ Separated (A := A) p v.steps S) ∧
        (Unique v p name F S ↔ Singles v p name F S ∧ Pairs v p name F S) ∧
        (Unique v p name F S → ∀ (J : Type) (u : J → A.Box), Function.Injective u →
          Unique v p name (pick F u) (fun j => S (u j))) := by
  obtain ⟨x,y,l,h⟩ := v
  obtain ⟨C,e,f⟩ := coordinates_boundary h
  subst x
  subst y
  let D : Board P := ⟨_,C.tile,C.input,C.output,List.finRange _,l,
    List.nodup_finRange _,List.mem_finRange,C.plotted⟩
  refine ⟨label D,Connections.labels C.plotted,?_⟩
  intro A F g S
  exact board_test (D := D) F g S

end PortContexts
end WeakUnits.Rewriting
