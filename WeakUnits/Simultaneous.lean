module
public import WeakUnits.Projection

@[expose] public section

/-!
# Existence and uniqueness of ordinary simultaneous contexts

In the conclusions the only new letters are the holes. Every other
generator retains its original label, including repetitions. The
auxiliary occurrence names used for scheduling have been removed.
-/
namespace WeakUnits.Rewriting
open Orders Line

variable {P : Rules} {A : Signature P.Edge} {D : Board P} {F : Fill A P.sig}
    {c : D.Event → Option A.Box} {s t : Context P A}

namespace Context.Placed

theorem unique_context (h : s.Placed F D c) (k : t.Placed F D c) (full : F.Complete) : s = t := by
  obtain ⟨H⟩ := h.panel full
  obtain ⟨a,f,rfl⟩ := s.rep
  obtain ⟨b,g,rfl⟩ := t.rep
  obtain ⟨m,_,r,u⟩ := placed_iff.mp h
  obtain ⟨n,_,v,w⟩ := placed_iff.mp k
  obtain ⟨p,hp,ep⟩ := H.lift full u f r
  obtain ⟨q,hq,eq⟩ := H.lift full w g v
  have e := (H.project).exchange (Partition.Context.unique H.partition hp hq)
  rw [ep,eq] at e
  exact Context.ext (Cell.eq.mpr ⟨m.trans n.symm,e⟩)

theorem contraction (h : s.Placed F D c) (full : F.Complete) (H : Panel D F c) :
    ∃ a, H.partition.Context D.input D.output a := by
  obtain ⟨p,g,rfl⟩ := s.rep
  obtain ⟨_,_,r,t⟩ := placed_iff.mp h
  obtain ⟨a,v,_⟩ := H.lift full t g r
  exact ⟨a,v⟩

theorem together (h : s.Placed F D c) (full : F.Complete) (H : Panel D F c)
    {i j : A.Box} (ne : i ≠ j) : Together D.order (H i).block (H j).block := by
  obtain ⟨a,g⟩ := h.contraction full H
  exact Partition.Context.pairs H.partition g (.inl i) (.inl j) (fun e => ne (Sum.inl.inj e))

end Context.Placed

namespace Panel
variable (H : Panel D F c)

/-- Lemma 2.2 for specified disjoint supports. The remaining boxes form
singleton parts, so the relation in this statement also retains paths
through any number of ordinary letters. -/
theorem collapse_iff (full : F.Complete) :
    (∃ s : Context P A, s.Placed F D c) ↔
      ∀ i, ¬ Relation.TransGen H.partition.diagram.Contracted i i := by
  rw [← H.partition.collapse D.plot]
  exact ⟨fun ⟨_,h⟩ => h.contraction full H,fun ⟨_,h⟩ => H.realize h⟩

theorem spare (x : Board.Spare (A := A) (D := D) c)
    (b : Board.Index (A := A) (D := D) c) (ne : b ≠ .inr x) :
    Together D.order (H.part b) (Block.atom D.tile x.val) := by
  apply Block.together_atom (H.partition.occurs b) _ (D.finite _)
  intro m
  exact ne (H.partition.disjoint b (.inr x) x.val m List.mem_cons_self)

theorem simultaneous (full : F.Complete) :
    (∀ i j, i ≠ j → Together D.order (H i).block (H j).block) ↔
    ∃ s : Context P A, s.Placed F D c ∧ ∀ t, t.Placed F D c → t = s := by
  constructor
  · intro pairs
    have all : ∀ a b, a ≠ b → Together D.order (H.partition.part a) (H.partition.part b) := by
      rintro (i|e) (j|f) ne
      · exact pairs i j (fun h => ne (congrArg Sum.inl h))
      · exact H.spare f _ ne
      · exact (H.spare e _ (Ne.symm ne)).symm
      · exact H.spare f _ ne
    obtain ⟨s,h,_⟩ := (H.partition.simultaneous D.plot).mp all
    obtain ⟨t,g⟩ := H.realize h
    exact ⟨t,g,fun _ k => k.unique_context g full⟩
  · rintro ⟨_,h,_⟩ i j ne
    exact h.together full H ne

end Panel

/-- Lemma 2.3 starting even with possibly overlapping subsets. Pairwise
witnesses force disjointness and determine the unique marking. -/
theorem simultaneous_context (full : F.Complete) (S : A.Box → D.Event → Prop)
    (occ : ∀ i, Occurrence D (F.insert i) (S i))
    (pairs : ∀ i j, i ≠ j → Together D.order (occ i).block (occ j).block) :
    ∃ (s : Context P A) (c : D.Event → Option A.Box),
      s.Placed F D c ∧ (∀ e i, c e = some i ↔ S i e) ∧
      ∀ (t : Context P A) (b : D.Event → Option A.Box),
        t.Placed F D b → (∀ e i, b e = some i ↔ S i e) → t = s := by
  classical
  let c (e : D.Event) := if h : ∃ i, S i e then some h.choose else none
  have spec (e : D.Event) (i : A.Box) : c e = some i ↔ S i e := by
    unfold c
    split
    · rename_i h
      rw [Option.some.injEq]
      refine ⟨fun r => r ▸ h.choose_spec,fun t => ?_⟩
      exact Classical.byContradiction (fun ne =>
        (pairs h.choose i ne).disjoint D.nodup
          (((occ _).support e).mpr h.choose_spec) (((occ _).support e).mpr t))
    · rename_i h
      exact ⟨fun e => by contradiction,fun t => False.elim (h ⟨_,t⟩)⟩
  let H : Panel D F c := fun i => { occ i with
    support := fun e => ((occ i).support e).trans (spec e i).symm }
  obtain ⟨s,g,_⟩ := (H.simultaneous full).mp pairs
  refine ⟨s,c,g,spec,fun t b u e => ?_⟩
  have eq : b = c := by
    funext x
    cases m : b x with
    | some i => exact ((spec x i).mpr ((e x i).mp m)).symm
    | none =>
      cases r : c x with
      | none => rfl
      | some i => exact m.symm.trans ((e x i).mpr ((spec x i).mp r))
  subst b
  exact u.unique_context g full

end WeakUnits.Rewriting
