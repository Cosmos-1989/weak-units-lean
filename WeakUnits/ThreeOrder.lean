module
public import WeakUnits.ThreePaths

@[expose] public section

/-! # The intrinsic order of occurrences of a three-arrow -/
namespace WeakUnits.Rewriting
open Orders Histories

variable {P : Rules} {Z : Three P} {E : Type} {l k : Steps3 Z}

namespace Marked
variable {s t : Script Z E}

theorem Move.plain_shift (h : Move s t) : Shift (plain s) (plain t) := by
  induction h with
  | first _ _ _ u => exact .first _ u
  | later _ _ ih => exact .later _ ih

theorem Reach.forget (h : Reach s t) : Exchange3 (plain s) (plain t) := by
  obtain ⟨_,p⟩ := h
  induction p with
  | done => exact .refl _
  | next a _ _ ih => exact .step a.plain_shift ih

theorem lift_shift (h : Shift l k) (e : plain s = l) :
    ∃ t, Move s t ∧ plain t = k := by
  induction h generalizing s with
  | first u g =>
    rcases s with _|⟨⟨a,b⟩,_|⟨⟨c,d⟩,s⟩⟩
    · cases e
    · cases e
    obtain ⟨rfl,j⟩ := List.cons.inj e
    obtain ⟨rfl,rfl⟩ := List.cons.inj j
    exact ⟨_,.first a c s g,rfl⟩
  | later _ _ ih =>
    rcases s with _|⟨x,s⟩
    · cases e
    obtain ⟨rfl,t⟩ := List.cons.inj e
    obtain ⟨u,h,rfl⟩ := ih t
    exact ⟨x::u,.later _ h,rfl⟩

theorem lift_exchange (h : Exchange3 l k) (e : plain s = l) :
    ∃ t, Reach s t ∧ plain t = k := by
  induction h generalizing s with
  | refl => exact ⟨s,.refl _,e⟩
  | step g _ ih =>
    obtain ⟨_,m,v⟩ := lift_shift g e
    obtain ⟨_,p,w⟩ := ih v
    exact ⟨_,(Reach.step m).trans p,w⟩

theorem forget_unique (nd : (labels s).Nodup) {t u : Script Z E}
    (h : Reach s t) (k : Reach s u) (e : plain t = plain u) : t = u := by
  classical
  exact congrArg Subtype.val (forget_injective (system nd) (observations nd)
    (x := (⟨t,h⟩ : Orbit s)) (y := (⟨u,k⟩ : Orbit s)) e)

def number (l : Steps3 Z) : Script Z (Fin l.length) := (List.finRange l.length).zip l

@[simp] theorem labels_number (l : Steps3 Z) :
    labels (number l) = List.finRange l.length := List.map_fst_zip (by simp)

@[simp] theorem plain_number (l : Steps3 Z) : plain (number l) = l :=
  List.map_snd_zip (by simp)

theorem nd_number (l : Steps3 Z) : (labels (number l)).Nodup := by
  rw [labels_number]; exact List.nodup_finRange _

def precedes (l : Steps3 Z) := Common (order (s := number l))

theorem strict_order (l : Steps3 Z) :
    (∀ a, ¬ precedes l a a) ∧
    (∀ a b c, precedes l a b → precedes l b c → precedes l a c) :=
  ⟨fun _ h => Nat.lt_irrefl _ (h (start (number l))),
    fun _ _ _ h k x => Nat.lt_trans (h x) (k x)⟩

theorem execute {t : Script Z (Fin l.length)} (h : Reach (number l) t) {a b v}
    (f : Flip a b (labels t) v) :
    (∃ u, Move t u ∧ labels u = v) ↔ ¬ precedes l a b ∧ ¬ precedes l b a := by
  unfold precedes
  rw [← executable_iff (system (nd_number l)) (x := ⟨t,h⟩) f]
  exact ⟨fun ⟨_,t,e⟩ => ⟨⟨_,h.trans (.step t)⟩,t,e⟩,
    fun ⟨x,g,e⟩ => ⟨x.val,g,e⟩⟩

def Graph (l k : Steps3 Z) (w : List (Fin l.length)) :=
  ∃ t, Reach (number l) t ∧ plain t = k ∧ labels t = w

theorem linearization (l : Steps3 Z) (w : List (Fin l.length)) :
    (List.finRange l.length).Perm w ∧ Orders.Extends (precedes l) w ↔
      ∃ k, Graph l k w ∧ ∀ k', Graph l k' w → k' = k := by
  have h := (history_correspondence (system (nd_number l)) (observations (nd_number l))
    (start (number l))).2 w
  have e : order (start (number l)) = List.finRange l.length := labels_number _
  rw [e] at h
  have eq (k) : Corresponds (order (s := number l)) read k w ↔ Graph l k w :=
    ⟨fun ⟨⟨t,h⟩,u,v⟩ => ⟨t,h,u,v⟩,fun ⟨t,h,u,v⟩ => ⟨⟨t,h⟩,u,v⟩⟩
  simp only [eq] at h
  exact h

theorem intrinsic (l k : Steps3 Z) :
    Exchange3 l k ↔ ∃ w, Graph l k w ∧ ∀ w', Graph l k w' → w' = w := by
  constructor
  · intro h
    obtain ⟨t,g,rfl⟩ := lift_exchange h (plain_number l)
    refine ⟨labels t,⟨t,g,rfl,rfl⟩,?_⟩
    rintro w ⟨u,d,e,rfl⟩
    exact congrArg labels (forget_unique (nd_number l) d g e)
  rintro ⟨_,⟨_,t,rfl,_⟩,_⟩
  simpa using t.forget

end Marked

def Cell3.Presents (a : Cell3 Z) (k : Steps3 Z) := ∃ p, a = ofPath p ∧ p.steps = k

theorem Cell3.presents_iff {p : Path3 Z} : (ofPath p).Presents k ↔ Exchange3 p.steps k := by
  constructor
  · rintro ⟨q,e,rfl⟩; exact (eq.mp e).2
  · intro h
    exact ⟨⟨_,_,_,h.preserves p.runs⟩,eq.mpr ⟨rfl,h⟩,rfl⟩

open Marked

/-- The order and exchange assertions of Theorem 3.2. All histories
in this statement are paths representing the indicated arrow. -/
theorem three_order (a : Cell3 Z) :
    ∃ l : Steps3 Z, a.Presents l ∧ l.length = a.count ∧
      (∀ i, ¬ precedes l i i) ∧
      (∀ i j k, precedes l i j → precedes l j k → precedes l i k) ∧
      (∀ k, a.Presents k ↔ ∃ w, Graph l k w ∧ ∀ v, Graph l k v → v = w) ∧
      (∀ w, (List.finRange l.length).Perm w ∧ Orders.Extends (precedes l) w ↔
        ∃ k, Graph l k w ∧ ∀ k', Graph l k' w → k' = k) ∧
      (∀ t, Reach (number l) t → ∀ i j v, Flip i j (labels t) v →
        ((∃ u, Move t u ∧ labels u = v) ↔ ¬ precedes l i j ∧ ¬ precedes l j i)) := by
  obtain ⟨p,rfl⟩ := a.rep
  exact ⟨p.steps,⟨p,rfl,rfl⟩,rfl,(strict_order _).1,(strict_order _).2,
    fun k => Cell3.presents_iff.trans (intrinsic _ k),linearization _,
    fun _ h _ _ _ f => execute h f⟩

end WeakUnits.Rewriting
