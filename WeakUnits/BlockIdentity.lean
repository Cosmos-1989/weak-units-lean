module
public import WeakUnits.SelectedOccurrences

@[expose] public section

/-!
# An occurrence is determined by its set of boxes

Equality of occupied boxes gives equality of the slice lists up to
internal exchanges. Fullness then gives both endpoints of the interval
and every input wire. The unwhiskered two-cells are equal. If the inner
history is fixed, even the lists of occurrence names coincide.
-/
namespace WeakUnits.Rewriting
open Orders Line

variable {P : Rules} {E : Type} {d : E → Tile P} {p q : List E} {a b : Block d}

theorem restrict_route {R : E → E → Prop} (h : Route R p q) (f : E → Bool) :
    Route R (p.filter f) (q.filter f) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih jh => exact ih.trans jh
  | swap u v i j m n =>
    cases h : f i <;> cases k : f j <;> simp only [List.filter_append,List.filter_cons,h,k]
      <;> first | exact .refl _ | exact .swap _ _ _ _ m n

theorem extract_subword {l r : List E} {f : E → Bool}
    (h : (l ++ p ++ r).Nodup) (e : ∀ a, f a = true ↔ a ∈ p) :
    (l ++ p ++ r).filter f = p := by
  obtain ⟨nd,_,right⟩ := List.pairwise_append.mp h
  have left := (List.pairwise_append.mp nd).2.2
  have empty : l.filter f = [] := List.filter_eq_nil_iff.mpr (fun a t u =>
    left a t a ((e a).mp u) rfl)
  have empty' : r.filter f = [] := List.filter_eq_nil_iff.mpr (fun a t u =>
    right a (List.mem_append_right _ ((e a).mp u)) a t rfl)
  have all : p.filter f = p := List.filter_eq_self.mpr (fun a => (e a).mpr)
  simp [empty,empty',all]

theorem internal {l r m n : List E} (h : Route (overlap d) (l ++ p ++ r) (m ++ q ++ n))
    (nd : (l ++ p ++ r).Nodup) (same : ∀ e, e ∈ p ↔ e ∈ q) :
    Route (overlap d) p q := by
  classical
  have t := restrict_route h (fun e => decide (e ∈ p))
  rw [extract_subword nd (fun e => decide_eq_true_iff),
      extract_subword (h.perm.nodup nd) (fun e => decide_eq_true_iff.trans (same e))] at t
  exact t

theorem relative_route (h : Route (overlap d) p q) {i : Nat}
    (lo : ∀ a ∈ p, i ≤ (d a).left) :
    Route (overlap (Tile.relative i ∘ d)) p q := by
  have tr (p : List E) (u : ∀ a ∈ p, i ≤ (d a).left) (j) :
      slice (Tile.relative i ∘ d) p j = slice d p (i+j) := by
    apply List.filter_congr
    intro a v
    apply Bool.eq_iff_iff.mpr
    simp only [onGap_true, Function.comp_apply,Tile.translate (u a v)]
  apply route_iff.mpr
  funext j
  rw [tr p lo,tr q (fun a v => lo a (h.perm.mem_iff.mpr v)),slices h]

theorem Line.same_width {E : Type} {x y : Line E} (h : Contains x 0 y)
    (e : mass x = mass y) : x = y := by
  obtain ⟨u,v,t,rfl⟩ := h
  obtain rfl := Line.zero t
  simp only [List.nil_append,mass_append] at e
  obtain rfl := Line.zero (a := v) (by omega)
  simp

namespace Block

theorem endpoints (same : ∀ e, e ∈ a.code ↔ e ∈ b.code) :
    a.left = b.left ∧ a.right = b.right := by
  have cov (i) : a.covers i ↔ b.covers i := by
    rw [a.support,b.support]
    simp only [Hit,same]
  have m := (cov a.left).mp ⟨Nat.le_refl _,a.pos⟩
  have n := (cov b.left).mpr ⟨Nat.le_refl _,b.pos⟩
  have u := (cov (a.right-1)).mp
    (by unfold covers; have := a.pos; omega)
  have v := (cov (b.right-1)).mpr
    (by unfold covers; have := b.pos; omega)
  unfold covers at *
  omega

theorem congruent (r : Route (overlap d) a.code b.code) :
    a.left = b.left ∧ a.lower = b.lower ∧ a.upper = b.upper ∧
    Exchange a.body b.body ∧ (a.body = b.body → a.code = b.code) := by
  obtain ⟨left,right⟩ := endpoints (a := a) (b := b) (fun _ => r.perm.mem_iff)
  have massEq : mass b.lower = mass a.lower := by
    unfold Block.right at right
    rw [left] at right
    exact (Nat.add_left_cancel right).symm
  have t := relative_route r a.inside.offset
  obtain ⟨k,h,e⟩ := a.inside.plot.permute t
  have g := b.inside.plot
  rw [← left] at g
  have f := (full_exchange a.inside.plot.run e).mp a.full
  have lt : Contains b.lower 0 a.lower := by
    apply h.recognize g ⟨[],[],rfl,by simp⟩ a.lower_ne
    intro i _ m
    rw [mass_nil,Nat.zero_add] at m
    exact h.full f m
  have low := (Line.same_width lt massEq).symm
  rw [← low] at g
  obtain ⟨e',up⟩ := h.det g
  refine ⟨left,low,up,e' ▸ e,?_⟩
  intro be
  rw [← be] at g
  exact a.inside.plot.rigid g (slices t)

theorem determined (nd : p.Nodup) (h : a.occurs p) (k : b.occurs p)
    (same : ∀ e, e ∈ a.code ↔ e ∈ b.code) :
    a.left = b.left ∧ a.lower = b.lower ∧ a.upper = b.upper ∧
    Exchange a.body b.body ∧ (a.body = b.body → a.code = b.code) := by
  obtain ⟨_,_,r⟩ := h
  obtain ⟨_,_,t⟩ := k
  exact congruent (internal ((route_rev r).trans t) (r.perm.nodup nd) same)

end Block
end WeakUnits.Rewriting
