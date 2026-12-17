module
public import WeakUnits.JoinFinite
public import WeakUnits.TopOrder
public import WeakUnits.BlockSchedules

@[expose] public section

/-! # Enumerating the internal cuts of a slot in inclusion order -/
namespace WeakUnits.Cutting
open Join Orders Factorizations
variable {E : Type} {R : E → E → Prop} {P : E → Prop}
  {l k : List (E → Bool)}

theorem ordered_subset (a : l.Pairwise StrictSub) (b : k.Pairwise StrictSub)
    (h : ∀ p ∈ l, p ∈ k) : l.Sublist k := by
  induction k generalizing l with
  | nil =>
    have u : l = [] := List.eq_nil_iff_forall_not_mem.mpr (fun p t => List.not_mem_nil (h p t))
    simp [u]
  | cons q k ih =>
    obtain ⟨s,t⟩ := List.pairwise_cons.mp b
    by_cases e : q ∈ l
    · cases l with
      | nil => contradiction
      | cons p l =>
        obtain ⟨d,f⟩ := List.pairwise_cons.mp a
        have u : p = q := by
          apply Classical.byContradiction
          intro z
          have v := d q ((List.mem_cons.mp e).resolve_left (Ne.symm z))
          have w := s p ((List.mem_cons.mp (h p List.mem_cons_self)).resolve_left z)
          exact z (funext fun x => Bool.eq_iff_iff.mpr ⟨v.1 x,w.1 x⟩)
        subst q
        apply List.Sublist.cons_cons
        apply ih f t
        intro x v
        exact (List.mem_cons.mp (h x (List.mem_cons_of_mem p v))).resolve_left (Ne.symm (d x v).2)
    apply List.Sublist.cons
    apply ih a t
    intro p v
    exact (List.mem_cons.mp (h p v)).resolve_left (fun eq => e (eq ▸ v))

structure Lists (F : Levels R P) (l : List (E → Bool)) : Prop where
  ordered : l.Pairwise StrictSub
  mem : ∀ p, p ∈ l ↔ F.has p

theorem Lists.unique {F : Levels R P} (h : Lists F l) (g : Lists F k) : l = k :=
  (ordered_subset h.ordered g.ordered (fun p t => (g.mem p).mpr ((h.mem p).mp t))).eq_of_length_le
    (ordered_subset g.ordered h.ordered (fun p t => (h.mem p).mpr ((g.mem p).mp t))).length_le

theorem enumerate (h : Listed E) (F : Levels R P) : ∃ l, Lists F l := by
  let I := {p // F.has p}
  have hI : Listed I := h.bits.embed (fun a => a.val) (fun _ _ => Subtype.ext)
  obtain ⟨s,t⟩ := h
  let rank (i : I) := (s.filter i.val).length
  have strict {i j : I} (u : Included i.val j.val) (v : i ≠ j) : rank i < rank j :=
    strict_index s ⟨u,fun e => v (Subtype.ext e)⟩ t
  have inj : Function.Injective rank := by
    intro i j e
    apply Classical.byContradiction
    intro z
    rcases F.chain i.property j.property with a|a
    · exact Nat.ne_of_lt (strict a z) e
    exact Nat.ne_of_gt (strict a (Ne.symm z)) e
  obtain ⟨l,g⟩ := hI
  obtain ⟨q,b,d⟩ := Rewriting.arrange rank inj l g
  refine ⟨q.map Subtype.val,⟨List.pairwise_map.mpr (d.imp ?_),?_⟩⟩
  · intro x y r
    have ne : x ≠ y := fun e => Nat.ne_of_lt r (congrArg rank e)
    exact ⟨(F.chain x.property y.property).resolve_right (fun u =>
      Nat.lt_asymm r (strict u (Ne.symm ne))),fun e => ne (Subtype.ext e)⟩
  intro p
  constructor
  · intro hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact i.property
  exact fun hp => List.mem_map.mpr ⟨⟨p,hp⟩,b _,rfl⟩

abbrev Flags (R : E → E → Prop) := Levels R (fun _ => True)

theorem Lists.chain {F : Flags R} (h : Lists F l) : Chain R l := by
  refine ⟨h.ordered,?_⟩
  intro p t
  have u := (h.mem p).mp t
  obtain ⟨⟨x,_,a⟩,⟨y,_,b⟩⟩ := F.across u
  exact ⟨fun v w => F.ideal u v w trivial,⟨x,a⟩,⟨y,b⟩⟩

def ofChain (h : Chain R l) : Flags R where
  has p := p ∈ l
  support _ _ _ := trivial
  ideal u x y _ := (h.2 _ u).1 x y
  across := by
    intro p hp
    obtain ⟨_,⟨x,a⟩,⟨y,b⟩⟩ := h.2 p hp
    exact ⟨⟨x,trivial,a⟩,⟨y,trivial,b⟩⟩
  chain := by
    intro p q hp hq
    exact List.Pairwise.forall_of_forall_of_flip
      (R := fun x y => Included x y ∨ Included y x) (fun _ _ => .inl fun _ => id)
      (h.1.imp fun t => .inl t.1) (h.1.imp fun t => .inr t.1) hp hq

end WeakUnits.Cutting
