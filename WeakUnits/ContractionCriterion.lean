module
public import WeakUnits.NamedRegions

@[expose] public section

/-! # Existence and uniqueness for arbitrary named supports -/
namespace WeakUnits.Rewriting
open Orders Line
namespace NamedRegions
variable {P : Rules} {A : Signature P.Edge} {D : Board P} {F : Fill A P.sig}
    {S : A.Box → D.Event → Prop} {c : D.Event → Option A.Box}
theorem occurrences (h : F.Complete) {s : Context P A} (e : Realizes S F s) :
    ∀ i, Nonempty (Occurrence D (F.insert i) (S i)) := by
  obtain ⟨_,p,b⟩ := e
  obtain ⟨u⟩ := p.panel h
  intro i
  exact ⟨{ u i with support := fun t => ((u i).support t).trans (b t i) }⟩

theorem Realizes.together (h : F.Complete) {s : Context P A} (e : Realizes S F s)
    (occ : ∀ i, Occurrence D (F.insert i) (S i)) {i j} (n : i ≠ j) :
    Together D.order (occ i).block (occ j).block := by
  obtain ⟨_,p,k⟩ := e
  let H : Panel D F _ := fun i => { occ i with
    support := fun t => ((occ i).support t).trans (k t i).symm }
  exact p.together h H n

/-- Lemma 2.2, with separate supports as input. Each named support
must be an occurrence, different names cannot share boxes and the
graph left after contraction and deletion of internal wires has no cycle.
The criterion includes families with no holes. -/
theorem lemma_2_2 (h : F.Complete) (S : A.Box → D.Event → Prop) :
    (∃ s : Context P A, Realizes S F s ∧ ∀ t, Realizes S F t → t = s) ↔
      (∀ i, Nonempty (Occurrence D (F.insert i) (S i))) ∧ Disjoint S ∧
        ∀ i, ¬ Relation.TransGen (Edge S) i i := by
  constructor
  · rintro ⟨s,p,_⟩
    refine ⟨occurrences h p,?_⟩
    obtain ⟨c,t,k⟩ := p
    rw [k.unique] at t
    obtain ⟨H⟩ := t.panel h
    exact ⟨k.disjoint,(H.collapse_iff h).mp ⟨s,t⟩⟩
  rintro ⟨o,u,a⟩
  let occ (i) := Classical.choice (o i)
  let H : Panel D F (mark S) := fun i => { occ i with
    support := fun t => ((occ i).support t).trans (u.names t i).symm }
  obtain ⟨s,p⟩ := (H.collapse_iff h).mpr a
  have r : Realizes S F s := ⟨mark S,p,u.names⟩
  exact ⟨s,r,fun _ t => Realizes.unique h t r⟩

theorem unique_of_occurrences (h : F.Complete)
    (occ : ∀ i, Occurrence D (F.insert i) (S i))
    (u : ∀ i j, i ≠ j → Together D.order (occ i).block (occ j).block) :
    ∃ s : Context P A, Realizes S F s ∧ ∀ t, Realizes S F t → t = s := by
  obtain ⟨s,c,t,b,_⟩ := simultaneous_context h S occ u
  have r : Realizes S F s := ⟨c,t,b⟩
  exact ⟨s,r,fun _ p => Realizes.unique h p r⟩

/-- In particular one full occurrence determines its one-hole context. -/
theorem single (h : F.Complete) (occ : ∀ i, Occurrence D (F.insert i) (S i))
    [Subsingleton A.Box] :
    ∃ s : Context P A, Realizes S F s ∧ ∀ t, Realizes S F t → t = s :=
  unique_of_occurrences h occ fun i j e => False.elim (e (Subsingleton.elim i j))

end NamedRegions
end WeakUnits.Rewriting
