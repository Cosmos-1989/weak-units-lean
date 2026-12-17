module
public import WeakUnits.WireSlices
public import WeakUnits.Planar

@[expose] public section

/-!
# Histories of a planar diagram are its linear extensions

Consecutive entries at a gap are related by the live wire through that
gap. The strict order is reachability along those wires. There are no
extra relations between boxes whose supports touch at a single endpoint.
-/
namespace WeakUnits.Rewriting
open Orders
variable {P : Rules} {E : Type} {d : E → Tile P} {p q : List E}
  {a b : E} {R : E → E → Prop} {s : E → Nat}

def flow (d : E → Tile P) (p : List E) := Relation.TransGen (Planar.sliceWire (slice d p))

theorem ranks_unique (h : p.Perm q)
    (l : p.Pairwise (fun a b => s a < s b)) (r : q.Pairwise (fun a b => s a < s b)) :
    p = q := by
  induction p generalizing q with
  | nil => exact h.symm.eq_nil.symm
  | cons a p ih =>
    cases q with
    | nil => exact h.eq_nil
    | cons b q =>
      obtain ⟨la,lp⟩ := List.pairwise_cons.mp l
      obtain ⟨rb,rq⟩ := List.pairwise_cons.mp r
      by_cases t : a = b
      · subst b
        exact congrArg (List.cons a) (ih h.cons_inv lp rq)
      have u := la b ((List.mem_cons.mp (h.mem_iff.mpr List.mem_cons_self)).resolve_left (Ne.symm t))
      have v := rb a ((List.mem_cons.mp (h.mem_iff.mp List.mem_cons_self)).resolve_left t)
      exact False.elim (Nat.lt_asymm u v)

theorem flow_forward (h : p.Pairwise (fun a b => s a < s b))
    (r : flow d p a b) : s a < s b := by
  refine Planar.forward_path ?_ r
  rintro a b ⟨i,k,x,y⟩
  obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp x
  obtain ⟨m,rfl⟩ := List.getElem?_eq_some_iff.mp y
  have t : (slice d p i).Pairwise (fun a b => s a < s b) := h.sublist List.filter_sublist
  exact List.pairwise_iff_getElem.mp t k (k+1) l m (Nat.lt_succ_self _)

theorem flow_slice (d : E → Tile P) (p : List E) (i : Nat) :
    (slice d p i).Pairwise (flow d p) :=
  List.pairwise_iff_getElem.mpr (fun _ _ _ h l => Planar.slice_path _ i l h)

theorem flow_order (d : E → Tile P) (nd : p.Nodup) :
    (∀ a, ¬ flow d p a a) ∧ (∀ a b c, flow d p a b → flow d p b c → flow d p a c) := by
  classical
  exact ⟨fun a t => Nat.lt_irrefl _ (flow_forward (increasing_positions nd) t),
    fun _ _ _ t r => Relation.TransGen.trans t r⟩

theorem rank_extends [DecidableEq E] (full : ∀ a, a ∈ p)
    (irr : ∀ a, ¬ R a a) (h : Orders.Extends R p) {a b} (r : R a b) :
    p.idxOf a < p.idxOf b := by
  have ha := List.idxOf_lt_length_of_mem (full a)
  have hb := List.idxOf_lt_length_of_mem (full b)
  rcases Nat.lt_trichotomy (p.idxOf a) (p.idxOf b) with t|t|t
  · exact t
  · cases index_injective (full a) (full b) t
    exact False.elim (irr _ r)
  have k := List.pairwise_iff_getElem.mp h _ _ hb ha t
  rw [List.getElem_idxOf,List.getElem_idxOf] at k
  exact False.elim (k r)

/-- All linear extensions, including a unique empty one when there are
no boxes, are obtained by exchanging disjoint tiles. -/
theorem schedule_iff (d : E → Tile P) (nd : p.Nodup) (full : ∀ a, a ∈ p) :
    Route (overlap d) p q ↔ p.Perm q ∧ Orders.Extends (flow d p) q := by
  classical
  constructor
  · intro r
    have eq : flow d p = flow d q := congrArg (fun t => Relation.TransGen (Planar.sliceWire t)) (slices r)
    rw [eq]
    have k := increasing_positions (r.perm.nodup nd)
    exact ⟨r.perm,k.imp fun lt rev => Nat.lt_asymm lt (flow_forward k rev)⟩
  · rintro ⟨perm,ext⟩
    have nq := perm.nodup nd
    have inc := @rank_extends E q (flow d p) _ (fun a => perm.mem_iff.mp (full a))
      (flow_order d nd).1 ext
    apply route_iff.mpr
    funext i
    exact ranks_unique (s := q.idxOf) (perm.filter (onGap d i))
      ((flow_slice d p i).imp (fun h => inc h))
      ((increasing_positions nq).sublist List.filter_sublist)

namespace Coordinates
variable {l k : History P} (C : Coordinates l)

def order := flow C.tile (List.finRange l.length)

def linear (q : List (Fin l.length)) : Prop :=
  (List.finRange l.length).Perm q ∧ Orders.Extends C.order q

theorem legal (q : List (Fin l.length)) :
    Route (overlap C.tile) (List.finRange l.length) q ↔ C.linear q :=
  schedule_iff _ (List.nodup_finRange _) List.mem_finRange

theorem realizes {q} (h : C.linear q) :
    ∃ k, Plot C.tile C.input q k C.output ∧ Exchange l k ∧
      ∀ k', Plot C.tile C.input q k' C.output → k' = k := by
  obtain ⟨k,t,e⟩ := C.plotted.permute ((C.legal _).mpr h)
  exact ⟨k,t,e,fun _ p => (p.det t).1⟩

theorem intrinsic (h : Exchange l k) :
    ∃ q, C.linear q ∧ Plot C.tile C.input q k C.output ∧
      ∀ r, C.linear r → Plot C.tile C.input r k C.output → r = q := by
  obtain ⟨q,t,m⟩ := C.plotted.move h
  refine ⟨q,(C.legal _).mp m,t,?_⟩
  intro r u v
  exact v.rigid t ((slices ((C.legal _).mpr u)).symm.trans (slices m))

end Coordinates

/-- Linear extension and rigidity statements in Lemma 2.1, starting
with any legal sequence of replacements. -/
theorem planar_order {x y : Word P} {l : History P} (h : Run x l y) :
    ∃ C : Coordinates l,
      (∀ a, ¬ C.order a a) ∧ (∀ a b c, C.order a b → C.order b c → C.order a c) ∧
      (∀ q, C.linear q → ∃ k, Plot C.tile C.input q k C.output ∧ Exchange l k ∧
        ∀ k', Plot C.tile C.input q k' C.output → k' = k) ∧
      (∀ k, Exchange l k → ∃ q, C.linear q ∧ Plot C.tile C.input q k C.output ∧
        ∀ r, C.linear r → Plot C.tile C.input r k C.output → r = q) := by
  obtain ⟨C⟩ := coordinates h
  have t := flow_order C.tile (List.nodup_finRange l.length)
  exact ⟨C,t.1,t.2,fun _ => C.realizes,fun _ => C.intrinsic⟩

end WeakUnits.Rewriting
