module
public import WeakUnits.SquareSyntax

@[expose] public section

/-!
# Event order and internal exchanges, with the square test expanded

This formulation works for arbitrary words of marked local actions.
For composable words the admissible exchanges preserve composability.
-/
namespace WeakUnits.Rewriting.Syntax
open Words Orders Factorizations

variable {P : Rules} {Z : Three P}

theorem forget_locks {K : List Nat} {l k : Steps3 Z} (h : Locked Swap K l k) : Exchange3 l k := by
  induction h with
  | refl => exact .refl _
  | one g _ => exact .one (Adjacent.shift_three g)
  | trans _ _ ih jh => exact ih.trans jh

/-- Prefix cuts as labelled subsets. -/
def prefixes (s : List (Fin n)) (K : List Nat) : List (Fin n → Bool) :=
  K.map fun k i => decide (s.idxOf i < k)

theorem event_order (l : List (Action Z)) :
    ∃ (R : Fin l.length → Fin l.length → Prop)
      (H : List (Fin l.length) → List (Action Z) → Prop),
      (∀ i, ¬ R i i) ∧ (∀ i j k, R i j → R j k → R i k) ∧
      H (List.finRange l.length) l ∧
      (∀ k, Locked ExchangePair [] l k ↔ ∃ w, H w k ∧ ∀ v, H v k → v = w) ∧
      (∀ w, (List.finRange l.length).Perm w ∧ Orders.Extends R w ↔
        ∃ k, H w k ∧ ∀ m, H w m → m = k) ∧
      (∀ p q i j k, H (p ++ i::j::q) k →
        ((∃ m, H (p ++ j::i::q) m ∧ Adjacent ExchangePair (p.length+1) k m) ↔
          ¬ R i j ∧ ¬ R j i)) ∧
      (∀ s t k m K, H s k → H t m →
        (Locked ExchangePair K k m ↔ prefixes s K = prefixes t K)) := by
  have eq : ExchangePair (Z := Z) = Swap := by
    funext a b c d
    exact propext swap_iff
  rw [eq]
  let n := Marked.number l
  let D := Marked.nd_number l
  refine ⟨Marked.precedes l,fun w k => Marked.Graph l k w,
    (Marked.strict_order l).1,(Marked.strict_order l).2,⟨n,.refl _,Marked.plain_number _,
      Marked.labels_number _⟩,?_,Marked.linearization l,?_,?_⟩
  · intro k
    rw [← Marked.intrinsic]
    exact ⟨forget_locks,Exchange3.locked⟩
  · rintro p q i j k ⟨s,h,rfl,e⟩
    have f : Flip i j (Marked.labels s) (p ++ j::i::q) := e.symm ▸ Flip.after i j p q
    constructor
    · rintro ⟨_,⟨t,r,_,g⟩,_⟩
      have a := Marked.system D
      have b : Flip i j (Marked.order (s := n) ⟨s,h⟩) (Marked.order (s := n) ⟨t,r⟩) :=
        by change Flip i j (Marked.labels s) (Marked.labels t); rw [g]; exact f
      exact ⟨b.reverse.pair (a.extends_order _),b.pair (a.extends_order _)⟩
    intro t
    obtain ⟨_,m,u⟩ := (Marked.execute h f).mpr t
    exact ⟨_,⟨_,h.trans (.step m),rfl,u⟩,Marked.swap_at (h.perm.nodup D) m e u⟩
  · rintro _ _ k m K ⟨s,r,rfl,rfl⟩ ⟨t,u,rfl,rfl⟩
    have eq : Locked Swap K (Marked.plain s) (Marked.plain t) ↔
        Within (Marked.order (s := n)) Marked.adjacent K ⟨s,r⟩ ⟨t,u⟩ := by
      constructor
      · intro h
        generalize a : Marked.plain s = k at h
        generalize b : Marked.plain t = m at h
        induction h generalizing s t with
        | refl =>
          have e := Marked.forget_unique D r u (a.trans b.symm)
          subst t; exact .refl _
        | one f v =>
          rw [← a] at f
          obtain ⟨p,q,i,j,w,e,g,m,h,z⟩ := Marked.lift_at f
          have d := Marked.forget_unique D (r.trans (.step m)) u (h.trans b.symm)
          subst t
          exact .swap (p := p) (q := q) (a := i) (b := j) m e z (g ▸ v)
        | trans x _ ih jh =>
          obtain ⟨_,g,e⟩ := Marked.lift_exchange (forget_locks x) a
          exact .trans (ih _ r _ (r.trans g) a e) (jh _ (r.trans g) _ u e b)
      intro h
      have k {x y : Marked.Orbit (Marked.number l)} (h :
          Within Marked.order Marked.adjacent K x y) : Locked Swap K (Marked.read x) (Marked.read y) := by
        induction h with
        | refl => exact .refl _
        | trans _ _ ih jh => exact ih.trans jh
        | swap m e g v => exact .one (Marked.swap_at (Marked.nodup D _) m e g) v
      exact k h
    exact eq.trans (within_iff (Marked.system D))

end WeakUnits.Rewriting.Syntax
