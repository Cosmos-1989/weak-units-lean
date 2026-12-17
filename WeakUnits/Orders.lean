module

public import Std

@[expose] public section

/-!
# Occurrence orders and simultaneous cuts

The input consists of *named* histories. In §3 of the paper the word property
and the cube argument let one start a reduced route with any adjacent inversion.
`shorten` proves this execution property from square and braid closure.
`attainable_iff` then gives all the linear extensions by moving the desired
first event to the front and recursing. The combined result is `occurrence_order`.

`Extends R w` forbids backward dependencies in a word. Occurrences are distinct
when the initial list has no duplicates. All permutations then share that fact.
The sorting and cut arguments work even for relations without transitivity.
-/

namespace WeakUnits.Orders

universe u
variable {E : Type u} {R : E → E → Prop} {s t : List E}

/-- No event depends on a later one. A word permuting the event list and
satisfying this predicate is a linear extension of a strict order. -/
def Extends (R : E → E → Prop) (w : List E) : Prop :=
  w.Pairwise (fun a b => ¬ R b a)

/-- Finite routes exchanging neighboring independent events. -/
inductive Route (R : E → E → Prop) : List E → List E → Prop
  | refl (w) : Route R w w
  | swap (p q : List E) (a b : E) (hab : ¬ R a b) (hba : ¬ R b a) :
      Route R (p ++ a :: b :: q) (p ++ b :: a :: q)
  | trans {x y z} : Route R x y → Route R y z → Route R x z

theorem Route.cons (a : E) (h : Route R s t) : Route R (a :: s) (a :: t) := by
  induction h with
  | refl w => exact .refl _
  | swap p q x y hxy hyx => exact .swap (a :: p) q x y hxy hyx
  | trans _ _ ih jh => exact .trans ih jh

theorem Route.perm (h : Route R s t) : s.Perm t := by
  induction h with
  | refl w => exact .refl _
  | swap p q x y _ _ => exact (List.Perm.swap y x q).append_left p
  | trans _ _ ih jh => exact .trans ih jh

/-- The local criterion for exchanging two neighboring events. -/
theorem adjacent_iff {p q : List E} {a b : E} (h : Extends R (p ++ a :: b :: q)) :
    Extends R (p ++ b :: a :: q) ↔ ¬ R a b ∧ ¬ R b a := by
  unfold Extends at *
  simp only [List.pairwise_append, List.pairwise_cons, List.forall_mem_cons] at *
  obtain ⟨hp, ⟨⟨hba, ha⟩, hb, hq⟩, hcross⟩ := h
  constructor
  · intro k
    exact ⟨k.2.1.1.1, hba⟩
  · intro k
    refine ⟨hp, ⟨⟨k.1, hb⟩, ha, hq⟩, ?_⟩
    intro z hz
    obtain ⟨za, zb, rest⟩ := hcross z hz
    exact ⟨zb, za, rest⟩

theorem Route.extends_of (h : Route R s t) (hs : Extends R s) : Extends R t := by
  induction h with
  | refl => exact hs
  | swap _ _ _ _ hab hba => exact (adjacent_iff hs).mpr ⟨hab, hba⟩
  | trans _ _ ih jh => exact jh (ih hs)

/-- Move an event past a prefix of incomparable events. -/
theorem move_to_front {p : List E} {a : E} (q : List E)
    (free : ∀ b ∈ p, ¬ R b a ∧ ¬ R a b) :
    Route R (p ++ a :: q) (a :: (p ++ q)) := by
  induction p with
  | nil => exact .refl _
  | cons x xs ih =>
    obtain ⟨⟨hx, hy⟩, rest⟩ := List.forall_mem_cons.mp free
    exact ((ih rest).cons x).trans (.swap [] (xs ++ q) x a hx hy)

/-- Connectivity of the graph of linear extensions, by adjacent swaps only. -/
theorem connected (hs : Extends R s) (ht : Extends R t) (perm : s.Perm t) :
    Route R s t := by
  induction t generalizing s with
  | nil =>
    rw [perm.eq_nil]
    exact .refl _
  | cons a t ih =>
    obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp (perm.mem_iff.mpr List.mem_cons_self)
    have rem : (p ++ q).Perm t := (List.perm_middle.symm.trans perm).cons_inv
    obtain ⟨left, right, cross⟩ := List.pairwise_append.mp hs
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ht
    have free : ∀ b ∈ p, ¬ R b a ∧ ¬ R a b := by
      intro b hb
      exact ⟨head b (rem.mem_iff.mp (List.mem_append_left q hb)),
        cross b hb a List.mem_cons_self⟩
    have smaller : Extends R (p ++ q) :=
      List.pairwise_append.mpr ⟨left, (List.pairwise_cons.mp right).2,
        fun b hb c hc => cross b hb c (List.mem_cons_of_mem a hc)⟩
    exact (move_to_front q free).trans ((ih smaller tail rem).cons a)

section Histories

variable [DecidableEq E] {H : List E → Prop}

/-- First occurrence positions are injective on names present in a list. -/
theorem index_injective {a b : E} (ha : a ∈ s) (hb : b ∈ s)
    (he : s.idxOf a = s.idxOf b) : a = b := by
  induction s with
  | nil => contradiction
  | cons x xs ih =>
    by_cases hxa : x = a
    · by_cases hxb : x = b
      · exact hxa.symm.trans hxb
      · subst a
        simp [List.idxOf_cons, beq_eq_false_iff_ne.mpr hxb] at he
    · by_cases hxb : x = b
      · subst b
        simp [List.idxOf_cons, beq_eq_false_iff_ne.mpr hxa] at he
      · exact ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa))
                 ((List.mem_cons.mp hb).resolve_left (Ne.symm hxb))
                 (by simpa [List.idxOf_cons, beq_eq_false_iff_ne.mpr hxa, beq_eq_false_iff_ne.mpr hxb] using he)

/-- An injective naming orders every pair in a given history. -/
theorem increasing_positions (nd : s.Nodup) :
    s.Pairwise (fun a b => s.idxOf a < s.idxOf b) := by
  induction s with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨hx, rest⟩ := List.nodup_cons.mp nd
    have differ : ∀ {a}, a ∈ xs → x ≠ a := by
      rintro a ha rfl
      exact hx ha
    apply List.pairwise_cons.mpr
    constructor
    · intro a ha
      simp [List.idxOf_cons, beq_eq_false_iff_ne.mpr (differ ha)]
    · exact List.Pairwise.imp_of_mem (fun {_ _} ha hb h => by
        simpa [List.idxOf_cons, beq_eq_false_iff_ne.mpr (differ ha), beq_eq_false_iff_ne.mpr (differ hb)] using h) (ih rest)

/-- The strict order common to all histories. -/
def Precedes (H : List E → Prop) (a b : E) : Prop :=
  ∀ w, H w → w.idxOf a < w.idxOf b

theorem precedes_irrefl (hs : H s) (a : E) : ¬ Precedes H a a :=
  fun h => Nat.lt_irrefl _ (h s hs)

theorem precedes_trans {a b c : E} (h : Precedes H a b) (k : Precedes H b c) :
    Precedes H a c :=
  fun w hw => Nat.lt_trans (h w hw) (k w hw)

theorem history_extends (hs : H s) (nd : s.Nodup) : Extends (Precedes H) s :=
  by
    apply (increasing_positions nd).imp
    intro a b h k
    exact Nat.lt_asymm h (k s hs)

/-- The local inversion rule yields *all* linear extensions, with no global
reachability or sorting hypothesis on the family of histories. -/
theorem attainable_iff (H : List E → Prop) (base : List E)
    (start : H base) (uniqueNames : base.Nodup)
    (names : ∀ v, H v → base.Perm v)
    (exchange : ∀ p q a b, H (p ++ a :: b :: q) →
      (∃ v, H v ∧ v.idxOf b < v.idxOf a) → H (p ++ b :: a :: q))
    (w : List E) :
    H w ↔ base.Perm w ∧ Extends (Precedes H) w := by
  constructor
  · intro hw
    exact ⟨names w hw, history_extends hw ((names w hw).nodup uniqueNames)⟩
  · rintro ⟨perm, ext⟩
    have sound : ∀ {s t}, Route (Precedes H) s t → H s → H t := by
      intro s t route
      induction route with
      | refl _ => exact fun h => h
      | trans _ _ ih jh => exact fun h => jh (ih h)
      | swap p q a b hab _ =>
        intro h
        apply exchange p q a b h
        have src := names _ h
        have nd := src.nodup uniqueNames
        have ne : a ≠ b := (List.pairwise_cons.mp (List.nodup_append.mp nd).2.1).1 b
          List.mem_cons_self
        apply Classical.byContradiction
        intro none
        apply hab
        intro v hv
        have mem := src.symm.trans (names _ hv)
        have ha : a ∈ v := mem.mem_iff.mp (by simp)
        have hb : b ∈ v := mem.mem_iff.mp (by simp)
        have hne : v.idxOf a ≠ v.idxOf b := fun e => ne (index_injective ha hb e)
        have hn : ¬ v.idxOf b < v.idxOf a := fun e => none ⟨v, hv, e⟩
        omega
    exact sound (connected (history_extends start uniqueNames) ext perm) start

end Histories

section Cuts

/-- A marked subset of events is a cut if the marked positions form an
initial segment. The two extreme cuts are allowed. -/
def Cut (p : E → Bool) (w : List E) : Prop :=
  w.Pairwise (fun a b => p b = true → p a = true)

/-- The condition for a subset to be an ideal of the event order. -/
def Ideal (R : E → E → Prop) (p : E → Bool) : Prop :=
  ∀ a b, R a b → p b = true → p a = true

/-- A stable partition puts the events selected by `p` first. -/
def separate (p : E → Bool) (w : List E) : List E :=
  w.filter p ++ w.filter (fun x => !p x)

/-- Stable partition preserves any pairwise constraint if all newly
ordered pairs satisfy it. -/
theorem partition_preserves {p : E → Bool} {F : E → E → Prop}
    (prior : s.Pairwise F) (cross : ∀ x y, p x = true → p y = false → F x y) :
    (separate p s).Pairwise F := by
  apply List.pairwise_append.mpr
  refine ⟨prior.filter _, prior.filter _, ?_⟩
  intro x hx y hy
  exact cross x y (List.mem_filter.mp hx).2 (by simpa using (List.mem_filter.mp hy).2)

theorem cut_separate (p : E → Bool) (w : List E) : Cut p (separate p w) := by
  apply List.pairwise_append.mpr
  refine ⟨?_, ?_, fun a ha _ _ _ => (List.mem_filter.mp ha).2⟩
  · apply List.pairwise_iff_forall_sublist.mpr
    intro a b h _
    exact (List.mem_filter.mp (h.subset List.mem_cons_self)).2
  · apply List.pairwise_iff_forall_sublist.mpr
    intro a b h hb
    have : b ∈ w.filter (fun x => !p x) := h.subset (by simp)
    simpa [hb] using (List.mem_filter.mp this).2

/-- A cut really is a concatenation of the selected and unselected subwords. -/
theorem cut_iff {p : E → Bool} : Cut p s ↔ s = separate p s := by
  constructor
  · intro hc
    induction s with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp hc
      cases he : p x with
      | true =>
        simpa [separate, List.filter_cons, he] using congrArg (List.cons x) (ih tail)
      | false =>
        have empty : xs.filter p = [] := List.filter_eq_nil_iff.mpr
          (fun y hy py => Bool.false_ne_true (he.symm.trans (head y hy py)))
        simpa [separate, List.filter_cons, he, empty] using congrArg (List.cons x) (ih tail)
  · intro h
    rw [h]
    exact cut_separate p s

/-- Any cut of an exhaustive linear extension is an ideal. -/
theorem cut_ideal {p : E → Bool} (full : ∀ a, a ∈ s)
    (hs : Extends R s) (hc : Cut p s) : Ideal R p := by
  intro a b hab pb
  cases pa : p a with
  | true => rfl
  | false =>
    rw [cut_iff.mp hc] at hs
    exact False.elim ((List.pairwise_append.mp hs).2.2 b
      (List.mem_filter.mpr ⟨full b, pb⟩) a (List.mem_filter.mpr ⟨full a, by simp [pa]⟩) hab)

/-- Every finite chain of ideals is simultaneously realized as prefixes
of one linear extension. For an exhaustive event list, strict chains
of proper nonempty ideals give successive nonempty layers. -/
theorem realize_chain (R : E → E → Prop) (base : List E) (start : Extends R base)
    (C : List (E → Bool)) (ideals : ∀ p ∈ C, Ideal R p)
    (nested : C.Pairwise (fun p q => ∀ a, p a = true → q a = true)) :
    ∃ w, base.Perm w ∧ Extends R w ∧ ∀ p ∈ C, Cut p w := by
  induction C with
  | nil => exact ⟨base, .refl _, start, by simp⟩
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.forall_mem_cons.mp ideals
    obtain ⟨incl, hn⟩ := List.pairwise_cons.mp nested
    obtain ⟨w, hw, he, hold⟩ := ih hps hn
    refine ⟨separate p w, hw.trans (List.filter_append_perm p w).symm, ?_, ?_⟩
    · apply partition_preserves he
      intro x y hx hy r
      exact Bool.false_ne_true (hy.symm.trans (hp y x r hx))
    · refine List.forall_mem_cons.mpr ⟨cut_separate p w, ?_⟩
      intro q hq
      exact partition_preserves (hold q hq) (fun x _ hx _ _ => incl q hq x hx)

/-- Forbid moving an event across any cut. -/
def WithCuts (R : E → E → Prop) (C : List (E → Bool)) (a b : E) : Prop :=
  R a b ∨ ∃ p ∈ C, p a = true ∧ p b = false

theorem extends_withCuts_iff {C : List (E → Bool)} :
    Extends (WithCuts R C) s ↔ Extends R s ∧ ∀ p ∈ C, Cut p s := by
  simp only [Extends, Cut, List.pairwise_iff_forall_sublist]
  constructor
  · intro h
    refine ⟨fun sub rev => h sub (.inl rev), ?_⟩
    intro p hp a b sub hb
    cases e : p a with
    | true => rfl
    | false => exact False.elim (h sub (.inr ⟨p, hp, hb, e⟩))
  · rintro ⟨he, hcut⟩ a b sub (r | ⟨p, hp, hb, ha⟩)
    · exact he sub r
    · exact Bool.false_ne_true (ha.symm.trans (hcut p hp sub hb))

/-- The permitted adjacent swaps for the enlarged relation are precisely
independent swaps *within* one layer. -/
theorem layer_swap_iff {C : List (E → Bool)} {a b : E} :
    (¬ WithCuts R C a b ∧ ¬ WithCuts R C b a) ↔
      (¬ R a b ∧ ¬ R b a ∧ ∀ p ∈ C, p a = p b) := by
  constructor
  · rintro ⟨h, k⟩
    refine ⟨fun ab => h (.inl ab), fun ba => k (.inl ba), ?_⟩
    intro p hp
    cases ha : p a <;> cases hb : p b
    · rfl
    · exact False.elim (k (.inr ⟨p, hp, hb, ha⟩))
    · exact False.elim (h (.inr ⟨p, hp, ha, hb⟩))
    · rfl
  · rintro ⟨ab, ba, same⟩
    constructor
    · rintro (r | ⟨p, hp, ha, hb⟩)
      · exact ab r
      · exact Bool.false_ne_true (hb.symm.trans ((same p hp).symm.trans ha))
    · rintro (r | ⟨p, hp, hb, ha⟩)
      · exact ba r
      · exact Bool.false_ne_true (ha.symm.trans ((same p hp).trans hb))

/-- Any two extensions displaying the same cuts are connected without
moving a single event across a cut. -/
theorem connected_relative (C : List (E → Bool)) (hs : Extends R s) (ht : Extends R t)
    (perm : s.Perm t) (cs : ∀ p ∈ C, Cut p s) (ct : ∀ p ∈ C, Cut p t) :
    Route (WithCuts R C) s t :=
  connected (extends_withCuts_iff.mpr ⟨hs, cs⟩) (extends_withCuts_iff.mpr ⟨ht, ct⟩) perm

end Cuts


section Words

/-- A single adjacent transposition with the two names in their original order. -/
inductive Flip (a b : E) : List E → List E → Prop
  | first (q : List E) : Flip a b (a :: b :: q) (b :: a :: q)
  | later {s t : List E} (x : E) : Flip a b s t → Flip a b (x :: s) (x :: t)

variable {a b c d : E} {v : List E}

theorem Flip.reverse (h : Flip a b s t) : Flip b a t s := by
  induction h with
  | first => exact .first _
  | later x _ ih => exact .later x ih

theorem Flip.after (a b : E) (p q : List E) :
    Flip a b (p ++ a :: b :: q) (p ++ b :: a :: q) := by
  induction p with
  | nil => exact .first _
  | cons x _ ih => exact .later x ih

theorem Flip.pair {P : E → E → Prop} (h : Flip a b s t) (hs : s.Pairwise P) : P a b := by
  induction h with
  | first => exact (List.pairwise_cons.mp hs).1 _ List.mem_cons_self
  | later _ _ ih => exact ih (List.pairwise_cons.mp hs).2

/-- Paths retain the length, so a route shortened by canceling inverse
transpositions can be used in a strong induction. -/
inductive Steps (A : List E → List E → Prop) : Nat → List E → List E → Prop
  | done (s : List E) : Steps A 0 s s
  | next {n : Nat} {s t v : List E} {a b : E} (allowed : A s t) (f : Flip a b s t)
      (rest : Steps A n t v) : Steps A (n+1) s v

variable {A : List E → List E → Prop} {n : Nat}

/-- Local laws on enabled edges. Replacing a two-step route by the other
half of a commuting square, or a three-step route by the other half of a
braid hexagon, preserves executability. An edge need not be enabled merely
because both its endpoints are attainable. -/
structure WordClosed (A : List E → List E → Prop) : Prop where
  square : ∀ {s t v u a b c d}, Flip a b s t → Flip c d t u →
    Flip c d s v → Flip a b v u → A s t → A t u → A s v ∧ A v u
  braid : ∀ {s t v u w z a b c d i j},
    Flip a b s t → Flip i j t u → Flip c d u z →
    Flip c d s v → Flip i j v w → Flip a b w z →
    A s t → A t u → A u z → A s v ∧ A v w ∧ A w z

/-- Two possible first inversions of a word coincide, commute, or overlap
in a length-three substring. In the last case transitivity makes the
middle swap of the braid an inversion as well. -/
theorem fork (I : E → E → Prop) (tr : ∀ x y z, I x y → I y z → I x z)
    (f : Flip a b s t) (g : Flip c d s v) (h : I a b) (k : I c d) :
    t = v ∨
    (∃ u, Flip c d t u ∧ Flip a b v u) ∨
    (∃ i j u w z, I i j ∧ Flip i j t u ∧ Flip c d u z ∧ Flip i j v w ∧ Flip a b w z) := by
  induction f generalizing v with
  | first q =>
    cases g with
    | first => exact .inl rfl
    | later _ g =>
      cases g with
      | first q =>
        exact .inr (.inr ⟨a, d, _, _, _, tr a b d h k, .later b (.first q),
          .first _, .first _, .later d (.first _)⟩)
      | later _ g =>
        exact .inr (.inl ⟨_, .later b (.later a g), .first _⟩)
  | later x f ih =>
    cases g with
    | first q =>
      cases f with
      | first q =>
        exact .inr (.inr ⟨c, b, _, _, _, tr c a b k h, .first _, .later b (.first _),
          .later a (.first _), .first _⟩)
      | later _ f =>
        exact .inr (.inl ⟨_, .first _, .later d (.later c f)⟩)
    | later _ g =>
      rcases ih g with eq | ⟨u, l, r⟩ | ⟨i, j, u, w, z, mid, l, l', r, r'⟩
      · exact .inl (congrArg (List.cons x) eq)
      · exact .inr (.inl ⟨x :: u, .later x l, .later x r⟩)
      · exact .inr (.inr ⟨i, j, x :: u, x :: w, x :: z, mid,
          .later x l, .later x l', .later x r, .later x r'⟩)

theorem Flip.mem (h : Flip a b s t) : a ∈ s ∧ b ∈ s := by
  induction h with
  | first => simp
  | later x _ ih => exact ⟨List.mem_cons_of_mem x ih.1, List.mem_cons_of_mem x ih.2⟩

theorem Flip.perm (h : Flip a b s t) : s.Perm t := by
  induction h with
  | first => exact .swap _ _ _
  | later x _ ih => exact .cons x ih

theorem Steps.perm (h : Steps A n s t) : s.Perm t := by
  induction h with
  | done => exact .refl _
  | next _ f _ ih => exact f.perm.trans ih

variable [DecidableEq E]

/-- A version of the word property for partially executable routes. Any
inverted adjacent pair is a possible first step, with a strictly shorter
route remaining. No connectivity or global order hypothesis is needed. -/
theorem shorten (closed : WordClosed A) (path : Steps A n s t) (nd : s.Nodup)
    (g : Flip c d s v) (inv : t.idxOf d < t.idxOf c) :
    A s v ∧ ∃ m, m < n ∧ Steps A m v t := by
  induction n using Nat.strongRecOn generalizing s c d v with
  | ind n ih =>
    cases path with
    | done =>
      exact False.elim (Nat.lt_asymm inv (g.pair (increasing_positions nd)))
    | @next k s r _ a b hs f tail =>
      have nr := f.perm.nodup nd
      have ht := f.perm.trans tail.perm
      have ne : t.idxOf a ≠ t.idxOf b := by
        intro e
        have hab : a ≠ b := f.pair nd
        exact hab (index_injective (ht.mem_iff.mp f.mem.1) (ht.mem_iff.mp f.mem.2) e)
      by_cases ab : t.idxOf b < t.idxOf a
      · rcases fork (fun x y => t.idxOf y < t.idxOf x)
            (fun _ _ _ h k => Nat.lt_trans k h) f g ab inv with
          eq | ⟨u, l, r'⟩ | ⟨i, j, u, w, z, middle, l, l', r', r''⟩
        · subst v
          exact ⟨hs, k, Nat.lt_succ_self _, tail⟩
        · obtain ⟨htur, m, bound, short⟩ := ih k (by omega) tail nr l inv
          obtain ⟨hv, hstep⟩ := closed.square f l g r' hs htur
          exact ⟨hv, m + 1, by omega, .next hstep r' short⟩
        · obtain ⟨hfirst, m, bound, first⟩ := ih k (by omega) tail nr l middle
          obtain ⟨hsecond, p, small, second⟩ := ih m (by omega) first (l.perm.nodup nr) l' inv
          obtain ⟨hv, hw, hz⟩ := closed.braid f l l' g r' r'' hs hfirst hsecond
          exact ⟨hv, p + 2, by omega, .next hw r' (.next hz r'' second)⟩
      · have ba : t.idxOf a < t.idxOf b := by omega
        obtain ⟨_, m, bound, back⟩ := ih k (by omega) tail nr f.reverse ba
        obtain ⟨hv, p, small, short⟩ := ih m (by omega) back nd g inv
        exact ⟨hv, p, by omega, short⟩

/-- For a connected nonempty family of named histories closed under the
two local word moves, the attainable permutations are exactly the linear
extensions of the common precedence order. -/
theorem occurrence_order (H : List E → Prop) (base : List E)
    (start : H base) (uniqueNames : base.Nodup)
    (moves : ∀ s t, H s → A s t → H t)
    (paths : ∀ s t, H s → H t → ∃ n, Steps A n s t)
    (closed : WordClosed A) (w : List E) :
    H w ↔ base.Perm w ∧ Extends (Precedes H) w := by
  have names : ∀ v, H v → base.Perm v := by
    intro v hv
    obtain ⟨_, path⟩ := paths _ _ start hv
    exact path.perm
  apply attainable_iff H base start uniqueNames names _ w
  rintro p q a b hs ⟨t, ht, inv⟩
  obtain ⟨_, path⟩ := paths _ _ hs ht
  obtain ⟨hv, _⟩ := shorten closed path ((names _ hs).nodup uniqueNames)
    (Flip.after a b p q) inv
  exact moves _ _ hs hv

/-- An adjacent swap is executable exactly when its events are incomparable.
The reverse implication uses a shortened path to exhibit an enabled edge. -/
theorem enabled_iff (H : List E → Prop)
    (moves : ∀ s t, H s → A s t → H t)
    (paths : ∀ s t, H s → H t → ∃ n, Steps A n s t)
    (closed : WordClosed A)
    (p q : List E) (a b : E) (hs : H (p ++ a :: b :: q))
    (nd : (p ++ a :: b :: q).Nodup) :
    A (p ++ a :: b :: q) (p ++ b :: a :: q) ↔ ¬ Precedes H a b ∧ ¬ Precedes H b a := by
  have adj := adjacent_iff (history_extends hs nd)
  have f := Flip.after a b p q
  have nd' := f.perm.nodup nd
  constructor
  · intro h
    exact adj.mp (history_extends (moves _ _ hs h) nd')
  · intro h
    have hv := (occurrence_order H _ hs nd moves paths closed _).mpr ⟨f.perm, adj.mpr h⟩
    obtain ⟨_, path⟩ := paths _ _ hs hv
    exact (shorten closed path nd f (f.reverse.pair (increasing_positions nd'))).1

end Words

section Contraction

/-- In a finite linear extension, the earliest strict predecessor of a
given event is minimal in the whole order. -/
theorem minimal_predecessor {y : E} (irr : ∀ x, ¬ R x x)
    (tr : ∀ a b c, R a b → R b c → R a c)
    (hs : Extends R s) (pred : ∃ x ∈ s, R x y) :
    ∃ e ∈ s, R e y ∧ ∀ z ∈ s, ¬ R z e := by
  induction s with
  | nil => simp at pred
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hs
    by_cases first : R a y
    · exact ⟨a, List.mem_cons_self, first, List.forall_mem_cons.mpr ⟨irr a, ha⟩⟩
    · obtain ⟨x, hx, hxy⟩ := pred
      have hxl : x ∈ l := (List.mem_cons.mp hx).resolve_left
        (fun e => first (e ▸ hxy))
      obtain ⟨e, he, hey, hmin⟩ := ih hl ⟨x, hxl, hxy⟩
      exact ⟨e, List.mem_cons_of_mem a he, hey, List.forall_mem_cons.mpr
        ⟨fun h => first (tr a e y h hey), hmin⟩⟩

/-- A nontrivial cut, neither empty nor the full set of events. -/
def ProperIdeal (R : E → E → Prop) (p : E → Bool) : Prop :=
  Ideal R p ∧ (∃ x, p x = true) ∧ (∃ y, p y = false)

/-- Inclusion of the marked subsets. -/
def Included (p q : E → Bool) : Prop := ∀ x, p x = true → q x = true

/-- The order-theoretic contraction in §4. If a comparable pair exists,
there is a fixed proper ideal and a monotone endomorphism bounding the
identity and the constant map from above. -/
theorem ideal_contraction [DecidableEq E] (R : E → E → Prop)
    (irr : ∀ x, ¬ R x x) (tr : ∀ a b c, R a b → R b c → R a c)
    (s : List E) (full : ∀ x, x ∈ s) (hs : Extends R s)
    (pair : ∃ x y, R x y) :
    ∃ (fixed : E → Bool) (f : (E → Bool) → E → Bool),
      ProperIdeal R fixed ∧
      (∀ p, ProperIdeal R p → ProperIdeal R (f p) ∧ Included p (f p) ∧ Included fixed (f p)) ∧
      (∀ p q, Included p q → Included (f p) (f q)) := by
  obtain ⟨x, y, rxy⟩ := pair
  obtain ⟨e, _, hey, hmin⟩ := minimal_predecessor irr tr hs ⟨x, full x, rxy⟩
  have hy : y ≠ e := by
    rintro rfl
    exact irr _ hey
  let singleton : E → Bool := fun a => decide (a = e)
  let adjoin : (E → Bool) → E → Bool := fun p a => p a || singleton a
  have he : singleton e = true := by simp [singleton]
  have hnot : singleton y = false := by simp [singleton, hy]
  have hsingle : Ideal R singleton := by
    intro a b hab hb
    have hbe : b = e := of_decide_eq_true hb
    exact False.elim (hmin a (full a) (hbe ▸ hab))
  refine ⟨singleton, adjoin, ⟨hsingle, ⟨e, he⟩, ⟨y, hnot⟩⟩, ?_, ?_⟩
  · rintro p ⟨hp, _, z, hz⟩
    refine ⟨⟨?_, ⟨e, by simp [adjoin, he]⟩, ?_⟩,
      fun a ha => by simp [adjoin, ha], fun a ha => by simp [adjoin, ha]⟩
    · intro a b hab hb
      rcases Bool.or_eq_true_iff.mp hb with pb | eb
      · exact Bool.or_eq_true_iff.mpr (.inl (hp a b hab pb))
      · exact Bool.or_eq_true_iff.mpr (.inr (hsingle a b hab eb))
    · by_cases hze : z = e
      · subst z
        have py : p y = false := by
          cases h : p y with
          | false => rfl
          | true => exact False.elim (Bool.false_ne_true (hz.symm.trans (hp e y hey h)))
        exact ⟨y, by simp [adjoin, py, hnot]⟩
      · exact ⟨z, by simp [adjoin, singleton, hz, hze]⟩
  · intro p q pq a ha
    exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp ha).imp (pq a) id)

end Contraction
end WeakUnits.Orders
