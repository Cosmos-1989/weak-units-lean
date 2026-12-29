module
public import WeakUnits.TypedPortReadings

@[expose] public section

/-! # The classification of histories with the object labels of the directed graph -/

namespace WeakUnits.Rewriting
namespace PortContexts
variable {P : Rules} {A : Signature P.Edge} {E : Type}
    {G : Incidence P.Edge} {i j : G.Obj}

open Connections

/-- For any numbering by position, one endpoint assignment works
throughout all linear extensions, including repeated occurrences. -/
theorem typed_history (v : Path P) (k : G.Legal P.sig) (w : G.Walk i v.src j) :
    let l := v.steps
    let p := List.finRange l.length
    let R := Relation.TransGen (Feeds p l)
    G.Walk i v.dst j ∧ ∀ name : Fin l.length → P.Box, l.map Step.rule = p.map name →
      ∃ a b : P.Box → G.Obj,
        (∀ r, G.Walk (a r) (P.input r) (b r) ∧ G.Walk (a r) (P.output r) (b r)) ∧
        (∀ q m, Recorded v.src v.dst l p name q m → Typed G i j m ∧
          ∀ e s, (e,s) ∈ q.zip m → At G i j s (a (name e)) (b (name e))) ∧
        (∀ q, p.Perm q ∧ Orders.Extends R q ↔
          ∃ m, Recorded v.src v.dst l p name q m ∧
            ∀ t, Recorded v.src v.dst l p name q t → t = m) ∧
        ∀ m, Exchange l m ↔ ∃ q, Recorded v.src v.dst l p name q m ∧
          ∀ r, Recorded v.src v.dst l p name r m → r = q := by
  obtain ⟨u,e,_,_,h,f,_⟩ := port_history v.runs
  refine ⟨(v.runs.walk k i j).mp w,?_⟩
  intro name d
  have t := unique_names (d.symm.trans e)
  subst name
  obtain ⟨a,b,r,z⟩ := forced (l := v.steps) (E := Fin v.steps.length) (i := i) (j := j) k
  exact ⟨a,b,r,fun q m => z _ _ q m w,h,f⟩

end PortContexts
end WeakUnits.Rewriting
