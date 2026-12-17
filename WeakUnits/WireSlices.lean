module
public import WeakUnits.WireTransport

@[expose] public section

/-!
# A complete invariant of exchange

The list at a gap records, in order, the boxes that change the live wire
above it. It is unchanged by an exchange. Equality of all these lists
allows the first requested box to be moved to the front. This also gives
rigidity when two lifts have the same unlabelled history.
-/
namespace WeakUnits.Rewriting
open Orders

variable {P : Rules} {E : Type} {d : E → Tile P} {p q : List E} {a b : E}

def onGap (d : E → Tile P) (i : Nat) (a : E) : Bool :=
  decide ((d a).left ≤ i ∧ i < (d a).right)

@[simp] theorem onGap_true (d : E → Tile P) (i : Nat) (a : E) :
    onGap d i a = true ↔ (d a).covers i := by simp [onGap,Tile.covers]

def slice (d : E → Tile P) (p : List E) (i : Nat) : List E := p.filter (onGap d i)

@[simp] theorem slice_mem {i} : a ∈ slice d p i ↔ a ∈ p ∧ (d a).covers i := by
  simp [slice]

@[simp] theorem slice_append (d : E → Tile P) (p q : List E) (i) :
    slice d (p ++ q) i = slice d p i ++ slice d q i := List.filter_append _ _

theorem slice_cons (d : E → Tile P) (a : E) (p : List E) (i) :
    slice d (a::p) i = if onGap d i a then a :: slice d p i else slice d p i := by
  simp [slice,List.filter_cons]

theorem slice_hit {i} (h : (d a).covers i) (p : List E) : slice d (a::p) i = a :: slice d p i := by
  rw [slice_cons,ite_eq_left ((onGap_true _ _ _).mpr h)]

theorem slice_miss {i} (h : ¬ (d a).covers i) (p : List E) : slice d (a::p) i = slice d p i := by
  rw [slice_cons,ite_eq_right (fun k => h ((onGap_true _ _ _).mp k))]

theorem slices (h : Route (overlap d) p q) : slice d p = slice d q := by
  induction h with
  | refl => rfl
  | trans _ _ ih jh => exact ih.trans jh
  | swap u v a b ne _ =>
    funext i
    rw [slice_append,slice_append]
    by_cases t : (d a).covers i
    · have k : ¬ (d b).covers i := fun r => ne ⟨i,t,r⟩
      rw [slice_miss k,slice_hit t,slice_miss k,slice_hit t]
    rw [slice_miss t,slice_cons,slice_cons (a := b) (p := a::v),slice_miss t]

theorem slice_cancel (h : slice d (a::p) = slice d (a::q)) : slice d p = slice d q := by
  funext i
  have r := congrFun h i
  by_cases t : (d a).covers i
  · rw [slice_hit t,slice_hit t] at r
    exact (List.cons.inj r).2
  rw [slice_miss t,slice_miss t] at r
  exact r

theorem first_mem {α : Type} {a : α} {l : List α} (h : a ∈ l) :
    ∃ p q, l = p ++ a :: q ∧ a ∉ p := by
  induction l with
  | nil => contradiction
  | cons b t ih =>
    by_cases e : a = b
    · subst b
      exact ⟨[],t,rfl,List.not_mem_nil⟩
    obtain ⟨p,q,rfl,v⟩ := ih ((List.mem_cons.mp h).resolve_left e)
    exact ⟨b::p,q,rfl,fun m => v ((List.mem_cons.mp m).resolve_left e)⟩

theorem route_iff : Route (overlap d) p q ↔ slice d p = slice d q := by
  refine ⟨slices,?_⟩
  intro h
  induction q generalizing p with
  | nil =>
    cases p with
    | nil => exact .refl _
    | cons a p =>
      have hit : (d a).covers (d a).left := ⟨Nat.le_refl _,(d a).pos⟩
      have k := congrFun h (d a).left
      rw [slice_hit hit] at k
      contradiction
  | cons a t ih =>
    have ha : a ∈ p := by
      have e : a ∈ slice d (a::t) (d a).left :=
        slice_mem.mpr ⟨List.mem_cons_self,Nat.le_refl _,(d a).pos⟩
      rw [← h] at e
      exact (slice_mem.mp e).1
    obtain ⟨u,v,rfl,first⟩ := first_mem ha
    have free (b : E) (k : b ∈ u) : ¬ overlap d a b := by
      rintro ⟨i,ai,bi⟩
      have eq := congrFun h i
      rw [slice_append,slice_hit ai,slice_hit ai] at eq
      have ne : slice d u i ≠ [] := List.ne_nil_of_mem (slice_mem.mpr ⟨k,bi⟩)
      cases r : slice d u i with
      | nil => exact ne r
      | cons c l =>
        rw [r,List.cons_append] at eq
        obtain rfl := (List.cons.inj eq).1
        exact first ((slice_mem.mp (r.symm ▸ List.mem_cons_self)).1)
    have m : Route (overlap d) (u ++ a::v) (a :: (u ++ v)) :=
      move_to_front v (fun b k => ⟨fun e => free b k (Tile.symm e),free b k⟩)
    exact m.trans ((ih (slice_cancel ((slices m).symm.trans h))).cons a)

variable {l k : History P} {x y z : Line P.Edge}

theorem Plot.rigid (h : Plot d x p l y) (g : Plot d x q l z) (e : slice d p = slice d q) :
    p = q := by
  induction h generalizing q with
  | nil => cases g; rfl
  | @cons _ _ _ a _ p _ first _ ih =>
    cases g with
    | @cons _ _ _ b _ q _ other tail =>
      have pos := first.same_left other
      have k := congrFun e (d a).left
      rw [slice_hit (a := a) (d := d) ⟨Nat.le_refl _,(d a).pos⟩,
        slice_hit (a := b) (d := d) (by rw [pos]; exact ⟨Nat.le_refl _,(d b).pos⟩)] at k
      obtain rfl := (List.cons.inj k).1
      obtain rfl := (first.det other).2
      exact congrArg (List.cons a) (ih tail (slice_cancel e))

theorem Plot.exchange_iff (h : Plot d x p l y) :
    Exchange l k ↔ ∃ q, Plot d x q k y ∧ slice d p = slice d q := by
  constructor
  · intro r
    obtain ⟨q,g,t⟩ := h.move r
    exact ⟨q,g,slices t⟩
  · rintro ⟨q,g,t⟩
    obtain ⟨_,u,v⟩ := h.permute (route_iff.mpr t)
    exact (u.det g).1 ▸ v

end WeakUnits.Rewriting
