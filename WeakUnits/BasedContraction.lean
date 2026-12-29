module
public import WeakUnits.BasedContexts

@[expose] public section

/-! # Contracting named occurrences with all the object incidence retained -/

namespace WeakUnits.Rewriting
namespace PortContexts
variable {P : Rules} {A : Signature P.Edge} {E : Type}
    {G : Incidence P.Edge} {i j : G.Obj}

open NamedRegions
variable {D : Board P} {F : Fill A P.sig} {S : A.Box → D.Event → Prop}

def Solves (G : Incidence P.Edge) (i j : G.Obj) (S : A.Box → D.Event → Prop)
    (F : Fill A P.sig) :=
  ∃ s : Based G i j A, Realizes S F s.raw ∧
    ∀ t : Based G i j A, Realizes S F t.raw → t = s

theorem some_based (k : G.Legal P.sig) (w : G.Walk i D.path.src j) :
    (∃ s, Realizes S F s) ↔ ∃ t : Based G i j A, Realizes S F t.raw := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨t,e⟩ := realize_based k w h
    exact ⟨t,e.symm ▸ h⟩
  rintro ⟨t,h⟩
  exact ⟨_,h⟩

theorem solves_iff (k : G.Legal P.sig) (w : G.Walk i D.path.src j) :
    Solves G i j S F ↔
      ∃ s : Context P A, Realizes S F s ∧ ∀ t, Realizes S F t → t = s := by
  constructor
  · rintro ⟨s,h,u⟩
    refine ⟨_,h,?_⟩
    intro t a
    obtain ⟨x,rfl⟩ := realize_based k w a
    exact congrArg Based.raw (u x a)
  rintro ⟨s,h,u⟩
  obtain ⟨x,rfl⟩ := realize_based k w h
  exact ⟨x,h,fun _ l => Based.ext (u _ l)⟩

theorem based_2_2 (k : G.Legal P.sig) (w : G.Walk i D.path.src j) (a : F.Complete) :
    Solves G i j S F ↔
      (∀ r, Nonempty (Occurrence D (F.insert r) (S r))) ∧ Disjoint S ∧
        ∀ r, ¬ Relation.TransGen (Edge S) r r :=
  (solves_iff k w).trans (lemma_2_2 a S)

theorem based_2_3 (k : G.Legal P.sig) (w : G.Walk i D.path.src j) (a : F.Complete)
    (o : ∀ r, Occurrence D (F.insert r) (S r)) :
    (∀ x y : A.Box, x ≠ y → let u := pair (A := A) x y
      ∃ t : Based G i j (select A u), Realizes (supports S u) (pick F u) t.raw) ↔
    Solves G i j S F := by
  rw [solves_iff k w,← lemma_2_3 a o]
  exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun _ =>
    (some_based k w).symm

end PortContexts
end WeakUnits.Rewriting
