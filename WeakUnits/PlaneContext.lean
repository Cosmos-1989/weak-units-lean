module
public import WeakUnits.BlockSchedules

@[expose] public section

/-!
# Planar contraction and simultaneous substitution

The hypotheses refer to subhistories in a given legal history. The
conclusion constructs an executable history in a new alphabet with one
letter for each named block. Substituting the original subhistories
recovers the old two-cell modulo exchange.
-/
namespace WeakUnits.Rewriting
open Orders Line
variable {P : Rules} {E B : Type} {d : E → Tile P} {p : List E}
    {x y : Line P.Edge} {l : History P}

/-- The two named blocks can be executed consecutively in this order.
No restriction is placed on the unselected boxes between them. -/
def Earlier (p : List E) (a b : Block d) : Prop :=
  ∃ u v w, Route (overlap d) p (u ++ a.code ++ v ++ b.code ++ w)

def Together (p : List E) (a b : Block d) : Prop := Earlier p a b ∨ Earlier p b a

namespace Partition
variable (D : Partition d p B)

def Context (x y : Line P.Edge) (s : History (Macro.rules D.part)) : Prop :=
  ∃ q : List B, q.Nodup ∧ (∀ b, b ∈ q) ∧
    Plot (Macro.tile D.part) x q s y ∧ Route (overlap d) p (Macro.names D.part q)

theorem earlier {a b : B} (h : Earlier p (D.part a) (D.part b)) :
    ∃ t, (∀ x y, D.diagram.wire x y → t x < t y) ∧ D.diagram.Separates t a b := by
  classical
  obtain ⟨u,v,w,e⟩ := h
  let s := u ++ (D.part a).code ++ v
  let q := s ++ (D.part b).code ++ w
  have inc : q.Pairwise (fun a b => q.idxOf a < q.idxOf b) :=
    increasing_positions (e.perm.nodup D.nodup)
  refine ⟨q.idxOf,?_,?_⟩
  · intro x y r
    have f : flow d p x y := .single r
    unfold flow at f
    rw [slices e] at f
    exact flow_forward inc f
  intro x y hx hy
  have k : (s ++ (D.part b).code).Pairwise (fun a b => q.idxOf a < q.idxOf b) :=
    (List.pairwise_append.mp inc).1
  apply (List.pairwise_append.mp k).2.2 x _ y ((D.owns y b).mp hy)
  exact List.mem_append_left v (List.mem_append_right u ((D.owns x a).mp hx))

theorem orderable (pairs : ∀ a b, a ≠ b → Together p (D.part a) (D.part b)) :
    D.diagram.PairwiseContexts := by
  intro a b ne
  rcases pairs a b ne with e|e
  · obtain ⟨s,h,t⟩ := D.earlier e
    exact ⟨s,h,.inl t⟩
  obtain ⟨s,h,t⟩ := D.earlier e
  exact ⟨s,h,.inr t⟩

theorem realize (h : Plot d x p l y) (e : D.diagram.PairwiseContexts) :
    ∃ s, D.Context x y s := by
  obtain ⟨r,inj,_,ord⟩ := Planar.simultaneous _ _ D.cover e
  obtain ⟨q,nd,full,t⟩ := D.schedule r inj ord
  obtain ⟨_,f,_⟩ := h.permute t
  obtain ⟨s,g,_⟩ := Macro.contract D.part f
  exact ⟨s,q,nd,full,g,t⟩

theorem ordered {q : List B} (t : Route (overlap d) p (Macro.names D.part q))
    {a b : B} {u v w : List B} (e : q = u ++ a :: (v ++ b :: w)) :
    Earlier p (D.part a) (D.part b) := by
  subst q
  refine ⟨Macro.names D.part u,Macro.names D.part v,Macro.names D.part w,?_⟩
  simpa only [Macro.names,List.flatMap_append,List.flatMap_cons,List.append_assoc] using t

theorem Context.pairs {s : History (Macro.rules D.part)} (c : D.Context x y s)
    (a b : B) (ne : a ≠ b) : Together p (D.part a) (D.part b) := by
  obtain ⟨q,_,full,_,t⟩ := c
  obtain ⟨u,v,e⟩ := List.mem_iff_append.mp (full a)
  have hb := full b
  rw [e,List.mem_append,List.mem_cons] at hb
  rcases hb with hb|h|hb
  · obtain ⟨m,n,rfl⟩ := List.mem_iff_append.mp hb
    right
    apply D.ordered t (u := m) (v := n) (w := v)
    simp [e]
  · exact False.elim (ne h.symm)
  · obtain ⟨m,n,rfl⟩ := List.mem_iff_append.mp hb
    exact .inl (D.ordered t e)

theorem Context.recovers {s : History (Macro.rules D.part)} (c : D.Context x y s)
    (h : Plot d x p l y) :
    Run (P := Macro.rules D.part) (read x) s (read y) ∧ Exchange l (Macro.expand D.part s) := by
  obtain ⟨q,_,_,z,t⟩ := c
  exact ⟨z.run,h.exchange_iff.mpr ⟨_,Macro.substitute D.part z,slices t⟩⟩

theorem Context.unique {s t : History (Macro.rules D.part)}
    (c : D.Context x y s) (f : D.Context x y t) : Exchange s t := by
  obtain ⟨q,_,_,h,r⟩ := c
  obtain ⟨q',_,_,g,u⟩ := f
  exact Macro.unique D.part D.disjoint h g ((route_rev r).trans u)

theorem collapse (h : Plot d x p l y) :
    (∃ s, D.Context x y s) ↔ ∀ b, ¬ Relation.TransGen D.diagram.Contracted b b := by
  classical
  constructor
  · rintro ⟨s,c⟩
    exact Planar.acyclic _ _ D.cover (D.orderable (c.pairs D))
  intro dag
  have inc := increasing_positions D.nodup
  have f : ∀ a b, D.diagram.wire a b → p.idxOf a < p.idxOf b :=
    fun _ _ t => flow_forward (d := d) inc (.single t)
  have inj : Function.Injective (fun a => p.idxOf a) :=
    fun {_ _} => index_injective (D.finite _) (D.finite _)
  have bound := fun a => List.idxOf_lt_length_of_mem (D.finite a)
  have rank := (Planar.collapse_iff D.diagram _ D.cover _ _ inj bound f).mp dag
  exact D.realize h ((Planar.simultaneous_iff D.diagram _ D.cover _ _ inj bound f).mpr rank)

/-- Simultaneous substitution for any partition of a positive history
into individually witnessed full occurrences, including singleton boxes. -/
theorem simultaneous (h : Plot d x p l y) :
    (∀ a b, a ≠ b → Together p (D.part a) (D.part b)) ↔
    ∃ s, D.Context x y s ∧ Run (P := Macro.rules D.part) (read x) s (read y) ∧
      Exchange l (Macro.expand D.part s) ∧ ∀ t, D.Context x y t → Exchange s t := by
  constructor
  · intro t
    obtain ⟨s,c⟩ := D.realize h (D.orderable t)
    obtain ⟨run,e⟩ := Context.recovers D c h
    exact ⟨s,c,run,e,fun _ => Context.unique D c⟩
  · rintro ⟨s,c,_⟩
    exact Context.pairs D c

end Partition
end WeakUnits.Rewriting
