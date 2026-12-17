module

public import WeakUnits.Orders

@[expose] public section

/-!
# Transport of occurrence names along histories

This treats two potential ambiguities in the order-of-occurrences argument
of §3. A point of `X` is a decorated history, with a word of occurrence
names and a list of observable steps. Both projections can initially have
nontrivial fibres.

First `names_unique` rules out monodromy of decorated histories over the
permutation of their names. Its assumptions concern single swaps and lifts
of squares and braid hexagons. Next `forget_injective` distinguishes two
different words of names by comparing the steps after the longest common
prefix. The geometric input consists of stability of earlier steps under
a swap and disjoint nonempty supports of the two possible outgoing steps.

The realization of these local hypotheses by planar contexts in a free
three-category lies outside this module.
-/

namespace WeakUnits.Histories

open WeakUnits.Orders

universe u v w z
variable {E : Type u} {X : Type v} {G : Type w} {B : Type z}
variable {name : X → List E} {A : X → X → Prop}
variable {x y : X} {n : Nat}

/-- An executable path in the space of decorated histories. -/
inductive Walk (name : X → List E) (A : X → X → Prop) : Nat → X → X → Prop
  | done (x : X) : Walk name A 0 x x
  | next {n : Nat} {x y z : X} {a b : E}
      (step : A x y) (flip : Flip a b (name x) (name y))
      (rest : Walk name A n y z) : Walk name A (n+1) x z

/-- Swaps are reversible and determined locally by the neighboring names
to exchange. Both sides of each local word move end at the same history. -/
structure LocalLifts (name : X → List E) (A : X → X → Prop) : Prop where
  reverse : ∀ {s t}, A s t → A t s
  unique : ∀ {s t u}, A s t → A s u → name t = name u → t = u
  square : ∀ {s t u : X} {v : List E} {a b c d},
    Flip a b (name s) (name t) → Flip c d (name t) (name u) →
    Flip c d (name s) v → Flip a b v (name u) →
    A s t → A t u → ∃ r, name r = v ∧ A s r ∧ A r u
  braid : ∀ {s t u z : X} {v w : List E} {a b c d i j},
    Flip a b (name s) (name t) → Flip i j (name t) (name u) → Flip c d (name u) (name z) →
    Flip c d (name s) v → Flip i j v w → Flip a b w (name z) →
    A s t → A t u → A u z → ∃ r k, name r = v ∧ name k = w ∧ A s r ∧ A r k ∧ A k z

theorem Walk.perm (h : Walk name A n x y) : (name x).Perm (name y) := by
  induction h with
  | done => exact .refl _
  | next _ f _ ih => exact f.perm.trans ih

variable [DecidableEq E]

/-- Moving a prescribed inversion to the beginning can be carried out
upstairs, with the old decorated endpoint unchanged. -/
theorem lift_first (laws : LocalLifts name A) (path : Walk name A n x y)
    (nd : (name x).Nodup) {c d : E} {v : List E} (g : Flip c d (name x) v)
    (inv : (name y).idxOf d < (name y).idxOf c) :
    ∃ r, name r = v ∧ A x r ∧ ∃ m, m < n ∧ Walk name A m r y := by
  induction n using Nat.strongRecOn generalizing x c d v with
  | ind n ih =>
    cases path with
    | done =>
      exact False.elim (Nat.lt_asymm inv (g.pair (increasing_positions nd)))
    | @next k s t _ a b hst f tail =>
      have nt := f.perm.nodup nd
      have ht := f.perm.trans tail.perm
      have ne : (name y).idxOf a ≠ (name y).idxOf b := by
        intro e
        have hab : a ≠ b := f.pair nd
        exact hab (index_injective (ht.mem_iff.mp f.mem.1) (ht.mem_iff.mp f.mem.2) e)
      by_cases ab : (name y).idxOf b < (name y).idxOf a
      · rcases fork (fun a b => (name y).idxOf b < (name y).idxOf a)
            (fun _ _ _ h k => Nat.lt_trans k h) f g ab inv with
          eq | ⟨u, l, r⟩ | ⟨i, j, u, w, z, mid, l, l', r, r'⟩
        · exact ⟨t, eq, hst, k, Nat.lt_succ_self _, tail⟩
        · obtain ⟨u', rfl, htu, m, bound, short⟩ := ih k (by omega) tail nt l inv
          obtain ⟨v', eq, hs, hv⟩ := laws.square f l g r hst htu
          rw [← eq] at r
          exact ⟨v', eq, hs, m + 1, by omega, .next hv r short⟩
        · obtain ⟨u', rfl, htu, m, bound, first⟩ := ih k (by omega) tail nt l mid
          obtain ⟨z', rfl, huz, p, small, second⟩ := ih m (by omega) first (l.perm.nodup nt) l' inv
          obtain ⟨v', w', eq, rfl, hs, hv, hw⟩ := laws.braid f l l' g r r' hst htu huz
          rw [← eq] at r
          exact ⟨v', eq, hs, p + 2, by omega, .next hv r (.next hw r' second)⟩
      · have ba : (name y).idxOf a < (name y).idxOf b := by omega
        obtain ⟨s', eq, hts', m, bound, back⟩ := ih k (by omega) tail nt f.reverse ba
        obtain rfl := laws.unique hts' (laws.reverse hst) eq
        obtain ⟨r, e, h, p, small, short⟩ := ih m (by omega) back nd g inv
        exact ⟨r, e, h, p, by omega, short⟩

/-- Every path returning to the same name list returns to the same
decorated history. The starting names can be chosen arbitrarily. -/
theorem names_unique (laws : LocalLifts name A) (path : Walk name A n x y)
    (nd : (name x).Nodup) (eq : name x = name y) : x = y := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    cases path with
    | done => rfl
    | @next k s t _ a b hst f tail =>
      have inv : (name y).idxOf a < (name y).idxOf b := by
        rw [← eq]
        exact f.pair (increasing_positions nd)
      obtain ⟨s', e, hts', m, bound, back⟩ :=
        lift_first laws tail (f.perm.nodup nd) f.reverse inv
      obtain rfl := laws.unique hts' (laws.reverse hst) e
      exact ih m (by omega) back nd eq


/-- Restrict attention to one connected component of decorated histories. -/
structure System (name : X → List E) (A : X → X → Prop) : Prop extends LocalLifts name A where
  paths : ∀ x y, ∃ n, Walk name A n x y
  nodup : ∀ x, (name x).Nodup

/-- Strict precedence in every decorated history. -/
def Common (name : X → List E) (a b : E) : Prop :=
  ∀ x, (name x).idxOf a < (name x).idxOf b

/-- A swap leaves all earlier observations unchanged. Its competing
outgoing steps use disjoint supports, with at least one box in the first. -/
structure Observations (name : X → List E) (A : X → X → Prop)
    (obs : X → List G) (support : G → B → Prop) : Prop where
  stable : ∀ {s t p q a b i}, A s t →
    name s = p ++ a :: b :: q → name t = p ++ b :: a :: q →
    i < p.length → (obs s)[i]? = (obs t)[i]?
  disjoint : ∀ {s t p q a b}, A s t →
    name s = p ++ a :: b :: q → name t = p ++ b :: a :: q →
    ∃ g h, (obs s)[p.length]? = some g ∧ (obs t)[p.length]? = some h ∧
      (∃ box, support g box) ∧ ∀ box, support g box → ¬ support h box

variable {obs : X → List G} {support : G → B → Prop}

omit [DecidableEq E] in
theorem System.perm (sys : System name A) (x y : X) : (name x).Perm (name y) := by
  obtain ⟨_, h⟩ := sys.paths x y
  exact h.perm

theorem System.injective (sys : System name A) (eq : name x = name y) : x = y := by
  obtain ⟨_, h⟩ := sys.paths x y
  exact names_unique sys.toLocalLifts h (sys.nodup _) eq

theorem System.extends_order (sys : System name A) (x : X) :
    Extends (Common name) (name x) := by
  apply (increasing_positions (sys.nodup x)).imp
  intro a b hab hba
  exact Nat.lt_asymm hab (hba x)

/-- An adjacent pair not forced in this order can be reversed in a
single executable step, without choosing a global marking section. -/
theorem lift_free (sys : System name A) {a b : E} {v : List E}
    (f : Flip a b (name x) v) (free : ¬ Common name a b) :
    ∃ y, A x y ∧ name y = v := by
  have witness : ∃ y, (name y).idxOf b < (name y).idxOf a := by
    apply Classical.byContradiction
    intro h
    apply free
    intro y
    have perm := sys.perm x y
    have ne : (name y).idxOf a ≠ (name y).idxOf b := by
      intro e
      have diff : a ≠ b := f.pair (sys.nodup x)
      exact diff (index_injective (perm.mem_iff.mp f.mem.1) (perm.mem_iff.mp f.mem.2) e)
    have hba : ¬ (name y).idxOf b < (name y).idxOf a := fun lt => h ⟨y, lt⟩
    omega
  obtain ⟨y, inv⟩ := witness
  obtain ⟨_, path⟩ := sys.paths x y
  obtain ⟨r, eq, h, _⟩ := lift_first sys.toLocalLifts path (sys.nodup _) f inv
  exact ⟨r, h, eq⟩

/-- Every sequence of order-compatible swaps lifts to decorated histories.
This requires no information about the unmarked steps. -/
theorem lift_route (sys : System name A) {s t : List E} (ex : name x = s)
    (route : Route (Common name) s t) : ∃ y, name y = t := by
  induction route generalizing x with
  | refl => exact ⟨x, ex⟩
  | swap p q a b hab _ =>
    have f : Flip a b (name x) (p ++ b :: a :: q) := by rw [ex]; exact Flip.after _ _ _ _
    obtain ⟨y, _, ey⟩ := lift_free sys f hab
    exact ⟨y, ey⟩
  | trans _ _ ih jh =>
    obtain ⟨_, ey⟩ := ih ex
    exact jh ey

/-- A word is realized by a unique decorated history exactly when it is
a linear extension of the common order on the names in a base history. -/
theorem linear_extension_iff (sys : System name A) (base : X) (w : List E) :
    ((name base).Perm w ∧ Extends (Common name) w) ↔
    ∃ x, name x = w ∧ ∀ y, name y = w → y = x := by
  constructor
  · rintro ⟨perm, ext⟩
    obtain ⟨x, hx⟩ := lift_route sys rfl (connected (sys.extends_order base) ext perm)
    exact ⟨x, hx, fun y hy => sys.injective (hy.trans hx.symm)⟩
  · rintro ⟨x, rfl, _⟩
    exact ⟨sys.perm base x, sys.extends_order x⟩

/-- On adjacent words, enabled swaps of decorated histories are exactly the
exchanges of incomparable names. -/
theorem swap_iff (sys : System name A) {a b : E} (f : Flip a b (name x) (name y)) :
    A x y ↔ ¬ Common name a b ∧ ¬ Common name b a := by
  constructor
  · intro _
    exact ⟨f.reverse.pair (sys.extends_order y), f.pair (sys.extends_order x)⟩
  · rintro ⟨hab, _⟩
    obtain ⟨r, hxr, er⟩ := lift_free sys f hab
    obtain rfl := sys.injective er
    exact hxr

/-- Lift swaps entirely inside a suffix. All earlier observations survive
the full route, by the local prefix law. -/
theorem lift_suffix (sys : System name A) (O : Observations name A obs support)
    {p s t : List E} {i : Nat} (e : name x = p ++ s) (hi : i < p.length)
    (route : Route (Common name) s t) :
    ∃ y, name y = p ++ t ∧ (obs x)[i]? = (obs y)[i]? := by
  induction route generalizing x with
  | refl => exact ⟨x, e, rfl⟩
  | swap l r a b hab _ =>
    have left : name x = (p ++ l) ++ a :: b :: r := by rw [List.append_assoc, e]
    have f : Flip a b (name x) ((p ++ l) ++ b :: a :: r) := by
      rw [left]
      exact Flip.after _ _ _ _
    obtain ⟨y, hxy, hy⟩ := lift_free sys f hab
    exact ⟨y, by rw [hy, List.append_assoc], O.stable hxy left hy
      (by rw [List.length_append]; omega)⟩
  | trans _ _ ih jh =>
    obtain ⟨y, ey, hy⟩ := ih e
    obtain ⟨z, ez, hz⟩ := jh ey
    exact ⟨z, ez, hy.trans hz⟩

/-- Two histories agreeing on a prefix of names also agree on all
the individual steps in that prefix. -/
theorem prefix_agreement (sys : System name A) (O : Observations name A obs support)
    {p s t : List E} {i : Nat} (ex : name x = p ++ s) (ey : name y = p ++ t)
    (hi : i < p.length) : (obs x)[i]? = (obs y)[i]? := by
  have left := sys.extends_order x
  have right := sys.extends_order y
  have perm := sys.perm x y
  rw [ex] at left perm
  rw [ey] at right perm
  have route : Route (Common name) s t :=
    connected (List.pairwise_append.mp left).2.1 (List.pairwise_append.mp right).2.1
      ((List.perm_append_left_iff _).mp perm)
  obtain ⟨z, ez, hz⟩ := lift_suffix sys O ex hi route
  obtain rfl := sys.injective (ez.trans ey.symm)
  exact hz


omit [DecidableEq E] in
/-- Two different permutations have different next names after a
common prefix. -/
theorem first_difference {s t : List E} (perm : s.Perm t) (ne : s ≠ t) :
    ∃ p a b l r, s = p ++ a :: l ∧ t = p ++ b :: r ∧ a ≠ b := by
  induction s generalizing t with
  | nil => exact False.elim (ne perm.nil_eq)
  | cons a s ih =>
    cases t with
    | nil => exact False.elim (ne perm.eq_nil)
    | cons b t =>
      by_cases hab : a = b
      · subst b
        obtain ⟨p, c, d, l, r, e, f, h⟩ :=
          ih perm.cons_inv (fun eq => ne (congrArg (List.cons a) eq))
        exact ⟨a :: p, c, d, l, r, congrArg (List.cons a) e, congrArg (List.cons a) f, h⟩
      · exact ⟨[], a, b, s, t, rfl, rfl, hab⟩

/-- At the first difference, both next occurrences can be made adjacent
in the given order. Swapping there realizes the other order with exactly
the same remaining names. -/
theorem adjacent_witness (sys : System name A)
    {p s t : List E} {a b : E}
    (ex : name x = p ++ a :: s) (ey : name y = p ++ b :: t) (ne : a ≠ b) :
    ∃ u v r, A u v ∧ name u = p ++ a :: b :: r ∧ name v = p ++ b :: a :: r := by
  have perm := sys.perm x y
  have right := sys.extends_order y
  rw [ex, ey] at perm
  rw [ey] at right
  have small := (List.perm_append_left_iff p).mp perm
  have hb : b ∈ s := (List.mem_cons.mp (small.mem_iff.mpr List.mem_cons_self)).resolve_left ne.symm
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hb
  have hx := sys.extends_order x
  rw [ex] at hx
  have left : Extends (Common name) (l ++ b :: r) :=
    (List.pairwise_cons.mp (List.pairwise_append.mp hx).2.1).2
  have b_first := (List.pairwise_cons.mp (List.pairwise_append.mp right).2.1).1
  have independent (z : E) (hz : z ∈ l) : ¬ Common name z b ∧ ¬ Common name b z := by
    have in_y : z ∈ b :: t := small.mem_iff.mp (by simp [hz])
    have nd := sys.nodup x
    rw [ex] at nd
    have diff : z ≠ b :=
      (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2).2.2
        z hz b List.mem_cons_self
    exact ⟨b_first z ((List.mem_cons.mp in_y).resolve_left diff),
      (List.pairwise_append.mp left).2.2 z hz b List.mem_cons_self⟩
  have route := (move_to_front r independent).cons a
  have prefixed : ∀ (p : List E),
      Route (Common name) (p ++ a :: (l ++ b :: r)) (p ++ a :: b :: (l ++ r)) := by
    intro pre
    induction pre with
    | nil => exact route
    | cons z _ ih => exact ih.cons z
  obtain ⟨u, eu⟩ := lift_route sys ex (prefixed p)
  have free : ¬ Common name a b :=
    b_first a ((List.mem_cons.mp (small.mem_iff.mp List.mem_cons_self)).resolve_left ne)
  have f : Flip a b (name u) (p ++ b :: a :: (l ++ r)) := by
    rw [eu]
    exact Flip.after _ _ _ _
  obtain ⟨v, huv, ev⟩ := lift_free sys f free
  exact ⟨u, v, l ++ r, huv, eu, ev⟩


/-- Forgetting the names is injective in a component of decorated histories.
A first differing pair would give disjoint outgoing steps carrying the same
observable step, contrary to the existence of a support box. -/
theorem forget_injective (sys : System name A) (O : Observations name A obs support)
    (same : obs x = obs y) : x = y := by
  apply sys.injective
  apply Classical.byContradiction
  intro diff
  obtain ⟨p, a, b, s, t, ex, ey, ne⟩ := first_difference (sys.perm x y) diff
  obtain ⟨u, v, r, huv, eu, ev⟩ := adjacent_witness sys ex ey ne
  obtain ⟨g, h, ug, vh, ⟨box, hit⟩, disjoint⟩ := O.disjoint huv eu ev
  rw [List.append_cons] at ex ey eu ev
  have ux := prefix_agreement sys O eu ex (i := p.length) (by simp)
  have vy := prefix_agreement sys O ev ey (i := p.length) (by simp)
  have gh : g = h := by
    rw [same] at ux
    exact Option.some.inj (ug.symm.trans (ux.trans (vy.symm.trans vh)))
  exact disjoint box hit (gh ▸ hit)


/-- The graph of the correspondence between observations and orders. -/
def Corresponds (name : X → List E) (obs : X → List G) (l : List G) (w : List E) : Prop :=
  ∃ x, obs x = l ∧ name x = w

/-- Unmarked histories in the component and linear extensions are in
bijection. The graph is total and single-valued in both directions. -/
theorem history_correspondence (sys : System name A) (O : Observations name A obs support)
    (base : X) :
    (∀ l, (∃ x, obs x = l) ↔
      ∃ w, Corresponds name obs l w ∧ ∀ w', Corresponds name obs l w' → w' = w) ∧
    (∀ w, ((name base).Perm w ∧ Extends (Common name) w) ↔
      ∃ l, Corresponds name obs l w ∧ ∀ l', Corresponds name obs l' w → l' = l) := by
  constructor
  · intro l
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨name x, ⟨x, rfl, rfl⟩, ?_⟩
      rintro w' ⟨y, hy, rfl⟩
      exact congrArg name (forget_injective sys O hy)
    · rintro ⟨_, ⟨x, hx, _⟩, _⟩
      exact ⟨x, hx⟩
  · intro w
    constructor
    · intro ext
      obtain ⟨x, rfl, unique⟩ := (linear_extension_iff sys base w).mp ext
      refine ⟨obs x, ⟨x, rfl, rfl⟩, ?_⟩
      rintro l' ⟨y, rfl, hy⟩
      exact congrArg obs (unique y hy)
    · rintro ⟨_, ⟨x, _, rfl⟩, _⟩
      exact ⟨sys.perm base x, sys.extends_order x⟩

/-- Exact executability, without supposing the flipped history exists. -/
theorem executable_iff (sys : System name A) {a b : E} {w : List E} (f : Flip a b (name x) w) :
    (∃ y, A x y ∧ name y = w) ↔ ¬ Common name a b ∧ ¬ Common name b a := by
  constructor
  · rintro ⟨y,h,rfl⟩
    exact (swap_iff sys f).mp h
  · exact fun h => lift_free sys f h.1

end WeakUnits.Histories
