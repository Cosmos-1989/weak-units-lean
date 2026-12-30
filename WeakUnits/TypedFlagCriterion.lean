module
public import WeakUnits.UniversalFlag
public import WeakUnits.TypedPortReadings

@[expose] public section

/-! # Simultaneous substitution and all restrictions under every valid labelling -/
namespace WeakUnits.Rewriting.PortContexts
open NamedRegions
variable {P : Rules} {A : Signature P.Edge} {E : Type}
    {G : Incidence P.Edge} {i j : G.Obj} {v : Path P}
    {p : List E} {name : E → P.Box} {F : Fill A P.sig}
    {S : A.Box → E → Prop} {s : Path (slots P A).rules}
variable {tag : Fin v.steps.length → P.Box}
    {T : A.Box → Fin v.steps.length → Prop}

theorem typed_criterion (k : G.Legal P.sig) (w : G.Walk i v.src j)
    (e : v.steps.map Step.rule = (List.finRange v.steps.length).map tag)
    (h : F.Complete) :
    let p := List.finRange v.steps.length
    (Family G i j v p tag F T ↔ Singles v p tag F T ∧ Separated (A := A) p v.steps T) ∧
    (Family G i j v p tag F T ↔ Singles v p tag F T ∧ Pairs v p tag F T) := by
  obtain ⟨l,u,g⟩ := contexts v
  obtain rfl := unique_names (u.symm.trans e)
  obtain ⟨_,a,b,r⟩ := g F h T
  have m : Family G i j v (List.finRange _) l F T ↔ Unique v (List.finRange _) l F T :=
    ⟨fun q => (coherent_iff k w).mp (self q),
      fun y J f j => (coherent_iff k w).mpr (r y J f j)⟩
  exact ⟨m.trans a,m.trans b⟩

theorem lemma_2_3 (k : G.Legal P.sig) (w : G.Walk i v.src j)
    (e : v.steps.map Step.rule = (List.finRange v.steps.length).map tag)
    (h : F.Complete) (a : Singles v (List.finRange _) tag F T) :
    Pairs v (List.finRange _) tag F T ↔ Family G i j v (List.finRange _) tag F T :=
  ⟨fun b => (typed_criterion k w e h).2.mpr ⟨a,b⟩,
    fun d => ((typed_criterion k w e h).2.mp d).2⟩

end WeakUnits.Rewriting.PortContexts
