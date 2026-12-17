module

public import Std

@[expose] public section

/-!
# Simultaneous planar substitution (Section 2)

This is the ordering part of the collapse and simultaneous substitution lemmas.
Blocks include the boxes outside the selected occurrences as singletons. Coordinates
are numbered *gaps* between consecutive distinct endpoints, so a block with endpoint
indices l, r meets exactly l ≤ i < r. Touching at an endpoint does not give overlap.

The input records the support and wire properties of a planar diagram. The result
constructs a common order of the blocks, and expands it to a history with each block
consecutive. It does not identify planar diagrams with arrows of a free 2-category.
-/

namespace WeakUnits.Planar

universe u v
variable {A : Type u} {B : Type v}

/-- Boxes A are partitioned into blocks B. Every block has support without gaps,
boxes above one gap are comparable by directed wire paths, and each internal wire
has positive width. -/
structure Diagram (A : Type u) (B : Type v) where
  block : A → B
  wire : A → A → Prop
  covers : A → Nat → Prop
  left : B → Nat
  right : B → Nat
  nonempty : ∀ b, left b < right b
  full : ∀ b i, (left b ≤ i ∧ i < right b) ↔ ∃ x, block x = b ∧ covers x i
  chain : ∀ x y i, x ≠ y → covers x i → covers y i →
    Relation.TransGen wire x y ∨ Relation.TransGen wire y x
  width : ∀ x y, wire x y → ∃ i, covers x i ∧ covers y i

/-- In schedule s every box of b precedes every box of c. -/
def Diagram.Separates (d : Diagram A B) (s : A → Nat) (b c : B) : Prop :=
  ∀ x y, d.block x = b → d.block y = c → s x < s y

/-- The witnessing order may be different for each pair. Only separation of
the two specified blocks is required, so the premise follows also from a
simultaneous two-hole context by expanding the two holes. -/
def Diagram.PairwiseContexts (d : Diagram A B) : Prop :=
  ∀ b c, b ≠ c → ∃ s : A → Nat, (∀ x y, d.wire x y → s x < s y) ∧
    (d.Separates s b c ∨ d.Separates s c b)

/-- The graph after contracting each block and discarding internal wires. -/
def Diagram.Contracted (d : Diagram A B) (b c : B) : Prop :=
  b ≠ c ∧ ∃ x y, d.block x = b ∧ d.block y = c ∧ d.wire x y

/-- Orient an overlap using the chain of boxes at any one common gap. -/
def Diagram.Step (d : Diagram A B) (b c : B) : Prop :=
  b ≠ c ∧ ∃ i x y, d.block x = b ∧ d.block y = c ∧
    d.covers x i ∧ d.covers y i ∧ Relation.TransGen d.wire x y

theorem forward_path {R : A → A → Prop} {s : A → Nat}
    (inc : ∀ x y, R x y → s x < s y)
    {x y : A} (p : Relation.TransGen R x y) : s x < s y := by
  induction p with
  | single e => exact inc _ _ e
  | tail _ e ih => exact Nat.lt_trans ih (inc _ _ e)

/-- Pairwise separation rules out opposite directions even if the two
paths are witnessed by different boxes in the respective blocks. -/
theorem Diagram.Step.no_reverse {d : Diagram A B} {b c : B}
    (bc : d.Step b c) (pair : d.PairwiseContexts)
    {y x : A} (hy : d.block y = c) (hx : d.block x = b) :
    ¬ Relation.TransGen d.wire y x := by
  obtain ⟨ne, _, a, z, ha, hz, _, _, path⟩ := bc
  obtain ⟨s, inc, sep | sep⟩ := pair b c ne
  · intro rev
    exact Nat.lt_asymm (sep x y hx hy) (forward_path inc rev)
  · exact (Nat.lt_asymm (sep z a hz ha) (forward_path inc path)).elim

/-- A direction witnessed at one gap holds at every common gap. -/
theorem Diagram.Step.at_gap {d : Diagram A B} {b c : B}
    (bc : d.Step b c) (pair : d.PairwiseContexts)
    {x y : A} {i : Nat} (hx : d.block x = b) (hy : d.block y = c)
    (cx : d.covers x i) (cy : d.covers y i) : Relation.TransGen d.wire x y := by
  have ne : x ≠ y := fun h => bc.1 (hx.symm.trans ((congrArg d.block h).trans hy))
  exact (d.chain x y i ne cx cy).resolve_right (bc.no_reverse pair hy hx)

/-- Eliminate the block with smallest right endpoint. All its neighbors meet
at its last gap. Each directed two-step path via the block therefore shortcuts
to a directed edge between the other two blocks. -/
theorem Diagram.shortcut (d : Diagram A B) (pair : d.PairwiseContexts)
    {x b y : B} (le₁ : d.right b ≤ d.right x) (le₂ : d.right b ≤ d.right y)
    (xb : d.Step x b) (by' : d.Step b y) : d.Step x y := by
  have hxy : x ≠ y := by
    intro he
    subst y
    obtain ⟨_, _, z, w, hz, hw, _, _, path⟩ := by'
    exact xb.no_reverse pair hz hw path
  have hx : d.left x < d.right b := by
    obtain ⟨_, i, a, z, ha, hz, ca, cz, _⟩ := xb
    exact Nat.lt_of_le_of_lt ((d.full x i).mpr ⟨a, ha, ca⟩).1
      ((d.full b i).mpr ⟨z, hz, cz⟩).2
  have hy : d.left y < d.right b := by
    obtain ⟨_, i, z, a, hz, ha, cz, ca, _⟩ := by'
    exact Nat.lt_of_le_of_lt ((d.full y i).mpr ⟨a, ha, ca⟩).1
      ((d.full b i).mpr ⟨z, hz, cz⟩).2
  let i := d.right b - 1
  have hb := d.nonempty b
  obtain ⟨a, ha, ca⟩ := (d.full x i).mp (by unfold i; omega)
  obtain ⟨z, hz, cz⟩ := (d.full b i).mp (by unfold i; omega)
  obtain ⟨w, hw, cw⟩ := (d.full y i).mp (by unfold i; omega)
  exact ⟨hxy, i, a, w, ha, hw, ca, cw,
    (xb.at_gap pair ha hz ca cz).trans (by'.at_gap pair hz hw cz cw)⟩

/-- A slot for a deleted vertex, after its incoming neighbors and before
all outgoing neighbors. -/
private theorem slot {xs : List B} {r : B → Nat} {P Q : B → Prop}
    (bound : ∀ x ∈ xs, r x < xs.length)
    (cross : ∀ x ∈ xs, ∀ y ∈ xs, P x → Q y → r x < r y) :
    ∃ q : Nat, q ≤ xs.length ∧ (∀ x ∈ xs, P x → r x < q) ∧
      (∀ y ∈ xs, Q y → q ≤ r y) := by
  classical
  let f (x : B) := if P x then r x + 1 else 0
  let ns := 0 :: xs.map f
  have hn : ns ≠ [] := by simp [ns]
  refine ⟨ns.max hn, ?_, ?_, ?_⟩
  · refine (List.max_le_iff hn).mpr ?_
    intro n h
    rcases List.mem_cons.mp h with h | h
    · exact h ▸ Nat.zero_le _
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    have := bound x hx
    unfold f
    split <;> omega
  · intro x hx hp
    have m : f x ∈ ns := List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨x, hx, rfl⟩))
    have le : f x ≤ ns.max hn := List.le_max_of_mem m
    rw [show f x = r x + 1 by simp [f, hp]] at le
    exact le
  · intro y hy hq
    refine (List.max_le_iff hn).mpr ?_
    intro n h
    rcases List.mem_cons.mp h with h | h
    · exact h ▸ Nat.zero_le _
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    unfold f
    split
    · exact cross x hx y hy ‹P x› hq
    · exact Nat.zero_le _

/-- Shifting existing ranks leaves q free. -/
private def shift (q n : Nat) := if n < q then n else n + 1

private theorem shift_strict {a b : Nat} (q : Nat) (lt : a < b) :
    shift q a < shift q b := by
  unfold shift
  split <;> split <;> omega

private theorem shift_inj (q : Nat) : Function.Injective (shift q) := by
  intro a b e
  unfold shift at e
  split at e <;> split at e <;> omega

private theorem order_on (d : Diagram A B) (pair : d.PairwiseContexts)
    (bs : List B) : ∃ r : B → Nat, (∀ x ∈ bs, r x < bs.length) ∧
      (∀ x ∈ bs, ∀ y ∈ bs, r x = r y → x = y) ∧
      ∀ x ∈ bs, ∀ y ∈ bs, d.Step x y → r x < r y := by
  classical
  by_cases empty : bs = []
  · exact ⟨fun _ => 0, by simp [empty]⟩
  let b := bs.minOn d.right empty
  have bm : b ∈ bs := List.minOn_mem
  let xs := bs.erase b
  have len : xs.length + 1 = bs.length := by
    have := List.length_pos_of_mem bm
    unfold xs
    rw [List.length_erase_of_mem bm]
    omega
  have rest : ∀ x ∈ bs, x ≠ b → x ∈ xs := fun _ h ne => (List.mem_erase_of_ne ne).mpr h
  have least : ∀ x ∈ xs, d.right b ≤ d.right x :=
    fun _ h => List.apply_minOn_le_of_mem (List.mem_of_mem_erase h)
  obtain ⟨r, bound, inj, inc⟩ := order_on d pair xs
  obtain ⟨q, hq, before, after⟩ := slot (P := fun x => d.Step x b) (Q := d.Step b)
    bound (fun x hx y hy xb by' => inc x hx y hy (d.shortcut pair (least x hx) (least y hy) xb by'))
  let f (x : B) := if x = b then q else shift q (r x)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    unfold f
    split
    · omega
    · have := bound x (rest x hx ‹x ≠ b›)
      unfold shift
      split <;> omega
  · intro x hx y hy eq
    unfold f at eq
    split at eq <;> split at eq
    · exact ‹x = b›.trans ‹y = b›.symm
    · unfold shift at eq
      split at eq <;> omega
    · unfold shift at eq
      split at eq <;> omega
    · exact inj _ (rest x hx ‹x ≠ b›) _ (rest y hy ‹y ≠ b›) (shift_inj q eq)
  · intro x hx y hy edge
    by_cases ex : x = b
    · subst x
      have ne := Ne.symm edge.1
      have le := after y (rest y hy ne) edge
      simp [f, ne, shift, Nat.not_lt.mpr le, Nat.lt_succ_of_le le]
    by_cases ey : y = b
    · subst y
      have lt := before x (rest x hx ex) edge
      simp [f, ex, shift, lt]
    simp only [f, ite_eq_right ex, ite_eq_right ey]
    exact shift_strict q (inc x (rest x hx ex) y (rest y hy ey) edge)
termination_by bs.length
decreasing_by
  classical
  rw [List.length_erase_of_mem List.minOn_mem]
  have := List.length_pos_of_mem (List.minOn_mem (f := d.right) (h := empty))
  omega

/-- Simultaneous substitution, at the level of orders. A collection of
individually witnessed pair separations admits a common order respecting
all paths between distinct blocks, including paths through other blocks. -/
theorem simultaneous (d : Diagram A B) (bs : List B) (cover : ∀ b, b ∈ bs)
    (pair : d.PairwiseContexts) :
    ∃ r : B → Nat, Function.Injective r ∧ (∀ b, r b < bs.length) ∧
      ∀ x y, Relation.TransGen d.wire x y → d.block x ≠ d.block y →
        r (d.block x) < r (d.block y) := by
  obtain ⟨r, bound, inj, inc⟩ := order_on d pair bs
  have ri : Function.Injective r := fun {x y} => inj x (cover x) y (cover y)
  have monotone : ∀ x y, d.wire x y → r (d.block x) ≤ r (d.block y) := by
    intro x y edge
    by_cases h : d.block x = d.block y
    · exact Nat.le_of_eq (congrArg r h)
    obtain ⟨i, cx, cy⟩ := d.width x y edge
    exact Nat.le_of_lt (inc _ (cover _) _ (cover _)
      ⟨h, i, x, y, rfl, rfl, cx, cy, .single edge⟩)
  refine ⟨r, ri, fun b => bound b (cover b), ?_⟩
  intro x y p ne
  have le : r (d.block x) ≤ r (d.block y) := by
    clear ne
    induction p with
    | single e => exact monotone _ _ e
    | tail _ e ih => exact Nat.le_trans ih (monotone _ _ e)
  exact Nat.lt_of_le_of_ne le (fun eq => ne (ri eq))

/-- In particular the contracted wire graph contains no directed cycle. -/
theorem acyclic (d : Diagram A B) (bs : List B) (cover : ∀ b, b ∈ bs)
    (pair : d.PairwiseContexts) (b : B) : ¬ Relation.TransGen d.Contracted b b := by
  obtain ⟨r, _, _, inc⟩ := simultaneous d bs cover pair
  have strict : ∀ x y, d.Contracted x y → r x < r y := by
    rintro _ _ ⟨ne, x, y, rfl, rfl, e⟩
    exact inc x y (.single e) ne
  exact fun cycle => Nat.lt_irrefl _ (forward_path strict cycle)

private theorem expand_lt {r : B → Nat} {s : A → Nat} {T : Nat}
    (d : Diagram A B) (bound : ∀ x, s x < T)
    {x y : A} (lt : r (d.block x) < r (d.block y)) :
    r (d.block x) * T + s x < r (d.block y) * T + s y := by
  have h := Nat.mul_le_mul_right T (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at h
  have := bound x
  omega

/-- Equivalence at history level. Given any finite initial history, a single
history can make all the blocks consecutive exactly when each pair admits a
witness. The construction preserves the old internal order on each block. -/
theorem simultaneous_iff (d : Diagram A B) (bs : List B) (cover : ∀ b, b ∈ bs)
    (s : A → Nat) (T : Nat) (inj : Function.Injective s)
    (bound : ∀ x, s x < T) (inc : ∀ x y, d.wire x y → s x < s y) :
    d.PairwiseContexts ↔ ∃ t : A → Nat, Function.Injective t ∧
      (∀ x y, d.wire x y → t x < t y) ∧
      (∀ x y, d.block x = d.block y → (t x < t y ↔ s x < s y)) ∧
      (∀ b c, b ≠ c → d.Separates t b c ∨ d.Separates t c b) := by
  constructor
  · intro pair
    obtain ⟨r, ri, _, path⟩ := simultaneous d bs cover pair
    let t := fun a => r (d.block a) * T + s a
    have less : ∀ x y, r (d.block x) < r (d.block y) → t x < t y :=
      fun _ _ h => expand_lt d bound h
    have inside : ∀ x y, d.block x = d.block y → (t x < t y ↔ s x < s y) := by
      intro x y e
      simp only [t, e, Nat.add_lt_add_iff_left]
    refine ⟨t, ?_, ?_, inside, ?_⟩
    · intro x y eq
      rcases Nat.lt_trichotomy (r (d.block x)) (r (d.block y)) with lt | e | gt
      · exact (Nat.ne_of_lt (less _ _ lt) eq).elim
      · unfold t at eq
        rw [e] at eq
        exact inj (Nat.add_left_cancel eq)
      · exact (Nat.ne_of_lt (less _ _ gt) eq.symm).elim
    · intro x y w
      by_cases e : d.block x = d.block y
      · exact (inside x y e).mpr (inc x y w)
      · exact less x y (path x y (.single w) e)
    · intro b c ne
      rcases Nat.lt_trichotomy (r b) (r c) with lt | e | gt
      · left
        intro x y hx hy
        exact less x y (by rwa [hx, hy])
      · exact (ne (ri e)).elim
      · right
        intro x y hx hy
        exact less x y (by rwa [hx, hy])
  · rintro ⟨t, _, forward, _, sep⟩ b c ne
    exact ⟨t, forward, sep b c ne⟩

/-- A finite nonempty set in an acyclic graph has a minimal vertex for
reachability, even when paths through vertices outside the set are allowed. -/
private theorem source {R : B → B → Prop}
    (dag : ∀ b, ¬ Relation.TransGen R b b) (bs : List B) (ne : bs ≠ []) :
    ∃ b ∈ bs, ∀ x ∈ bs, ¬ Relation.TransGen R x b := by
  induction bs with
  | nil => contradiction
  | cons b xs ih =>
    by_cases e : xs = []
    · subst xs
      exact ⟨b, by simp, by simpa using dag b⟩
    obtain ⟨p, hp, minimal⟩ := ih e
    by_cases before : Relation.TransGen R b p
    · refine ⟨b, List.mem_cons_self, ?_⟩
      intro x hx path
      rcases List.mem_cons.mp hx with rfl | hx
      · exact dag _ path
      · exact minimal x hx (path.trans before)
    · refine ⟨p, List.mem_cons_of_mem _ hp, ?_⟩
      intro x hx path
      rcases List.mem_cons.mp hx with rfl | hx
      · exact before path
      · exact minimal x hx path

/-- A general finite topological sort, independent of supports. -/
theorem topological {R : B → B → Prop} (dag : ∀ b, ¬ Relation.TransGen R b b)
    (bs : List B) : ∃ r : B → Nat, ∀ x ∈ bs, ∀ y ∈ bs, R x y → r x < r y := by
  classical
  by_cases e : bs = []
  · exact ⟨fun _ => 0, by simp [e]⟩
  obtain ⟨b, bm, minimal⟩ := source dag bs e
  obtain ⟨r, inc⟩ := topological dag (bs.erase b)
  refine ⟨fun x => if x = b then 0 else r x + 1, ?_⟩
  intro x hx y hy edge
  have ne : y ≠ b := by
    rintro rfl
    exact minimal x hx (.single edge)
  simp only [ite_eq_right ne]
  split
  · exact Nat.zero_lt_succ _
  · exact Nat.succ_lt_succ
      (inc x ((List.mem_erase_of_ne ‹x ≠ b›).mpr hx) y ((List.mem_erase_of_ne ne).mpr hy) edge)
termination_by bs.length
decreasing_by
  classical
  rw [List.length_erase_of_mem bm]
  have := List.length_pos_of_mem bm
  omega

/-- The collapse test on a fixed partition. The initial finite schedule makes
the inside of every block executable. Acyclicity is then necessary and
sufficient for one history in which all the blocks are consecutive. -/
theorem collapse_iff (d : Diagram A B) (bs : List B) (cover : ∀ b, b ∈ bs)
    (s : A → Nat) (T : Nat) (inj : Function.Injective s)
    (bound : ∀ x, s x < T) (inc : ∀ x y, d.wire x y → s x < s y) :
    (∀ b, ¬ Relation.TransGen d.Contracted b b) ↔
    ∃ t : A → Nat, Function.Injective t ∧
      (∀ x y, d.wire x y → t x < t y) ∧
      (∀ x y, d.block x = d.block y → (t x < t y ↔ s x < s y)) ∧
      (∀ b c, b ≠ c → d.Separates t b c ∨ d.Separates t c b) := by
  classical
  rw [← simultaneous_iff d bs cover s T inj bound inc]
  refine ⟨?_, acyclic d bs cover⟩
  intro dag
  obtain ⟨r, step⟩ := topological dag bs
  -- Distinguish the two selected blocks with one extra bit if they
  -- happen to tie in the topological rank.
  intro b c ne
  let w := fun a => if d.block a = b then 0 else 1
  let q := fun a => r (d.block a) * 2 + w a
  let t := fun a => q a * T + s a
  have long : ∀ x y, q x < q y → t x < t y := by
    intro x y h
    have m := Nat.mul_le_mul_right T (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at m
    have := bound x
    unfold t
    omega
  refine ⟨t, ?_, ?_⟩
  · intro x y e
    by_cases eq : d.block x = d.block y
    · simpa [t, q, w, eq] using inc x y e
    have h := step _ (cover _) _ (cover _) ⟨eq, x, y, rfl, rfl, e⟩
    apply long x y
    unfold q w
    split <;> split <;> omega
  · by_cases le : r b ≤ r c
    · left
      intro x y hx hy
      apply long x y
      simp only [q, w, hx, hy, ite_true, ite_eq_right (Ne.symm ne)]
      omega
    · right
      intro y x hy hx
      apply long y x
      simp only [q, w, hx, hy, ite_true, ite_eq_right (Ne.symm ne)]
      omega

/-! ## Obtaining the chain and width conditions from vertical slices

A slice is the history of changes to the wire through a gap. The only edges
in this representation are successive boxes of a slice. No order or coherence
between boxes on distinct slices is assumed in constructing the diagram.
-/

/-- Wire relation generated by consecutive entries in the vertical slices. -/
def sliceWire (slices : Nat → List A) (x y : A) : Prop :=
  ∃ i k, (slices i)[k]? = some x ∧ (slices i)[k + 1]? = some y

theorem slice_path (slices : Nat → List A) (i : Nat) {j k : Nat}
    (lt : j < k) (endBound : k < (slices i).length) :
    Relation.TransGen (sliceWire slices) (slices i)[j] (slices i)[k] := by
  induction k with
  | zero => omega
  | succ k ih =>
    have left : k < (slices i).length := by omega
    have last : sliceWire slices (slices i)[k] (slices i)[k+1] :=
      ⟨i, k, List.getElem?_eq_getElem left, List.getElem?_eq_getElem endBound⟩
    by_cases e : j = k
    · subst j
      exact .single last
    · exact .tail (ih (by omega) left) last

/-- Recover the planar ordering data from the slices, a partition, and the
gap interval occupied by each block. -/
def Diagram.ofSlices (slices : Nat → List A) (block : A → B) (left right : B → Nat)
    (nonempty : ∀ b, left b < right b)
    (full : ∀ b i, (left b ≤ i ∧ i < right b) ↔ ∃ x, block x = b ∧ x ∈ slices i) :
    Diagram A B where
  block := block
  wire := sliceWire slices
  covers x i := x ∈ slices i
  left := left
  right := right
  nonempty := nonempty
  full := full
  chain := by
    intro x y i ne hx hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    rcases Nat.lt_trichotomy j k with lt | eq | gt
    · exact .inl (slice_path slices i lt hk)
    · subst k
      exact (ne rfl).elim
    · exact .inr (slice_path slices i gt hj)
  width := by
    rintro x y ⟨i, k, hx, hy⟩
    exact ⟨i, List.mem_of_getElem? hx, List.mem_of_getElem? hy⟩

/-! ## Example family: stacks of pinched horizontal bands

Each of m parallel wires undergoes n unary changes. A block is one horizontal
row of m boxes. For m ≥ 2 these are full occurrences even though the boxes in
a row touch only at their endpoints.
-/

namespace Bands

def slices (m n i : Nat) : List (Fin m × Fin n) :=
  if h : i < m then (List.finRange n).map (fun j => (⟨i, h⟩, j)) else []

def diagram (m n : Nat) (hm : 0 < m) : Diagram (Fin m × Fin n) (Fin n) :=
  Diagram.ofSlices (slices m n) Prod.snd (fun _ => 0) (fun _ => m)
    (fun _ => hm) (by
      intro b i
      constructor
      · rintro ⟨_, hi⟩
        refine ⟨(⟨i, hi⟩, b), rfl, ?_⟩
        rw [slices, dite_eq_left hi]
        exact List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩
      · rintro ⟨x, _, hx⟩
        by_cases hi : i < m
        · exact ⟨Nat.zero_le _, hi⟩
        · simp [slices, hi] at hx)

theorem row_forward (m n : Nat) (x y : Fin m × Fin n)
    (edge : sliceWire (slices m n) x y) : x.2.val < y.2.val := by
  obtain ⟨i, k, hx, hy⟩ := edge
  by_cases hi : i < m
  · rw [slices, dite_eq_left hi] at hx hy
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hy
    simp [List.getElem_map, List.getElem_finRange]
  · simp [slices, hi] at hx

theorem pairwise (m n : Nat) (hm : 0 < m) : (diagram m n hm).PairwiseContexts := by
  intro b c ne
  refine ⟨fun x => x.2.val, row_forward m n, ?_⟩
  rcases Nat.lt_trichotomy b.val c.val with lt | eq | gt
  · left
    rintro x y rfl rfl
    exact lt
  · exact (ne (Fin.ext eq)).elim
  · right
    rintro x y rfl rfl
    exact gt

theorem no_cycle (m n : Nat) (hm : 0 < m) (b : Fin n) :
    ¬ Relation.TransGen (diagram m n hm).Contracted b b :=
  acyclic _ (List.finRange n) List.mem_finRange (pairwise m n hm) b

end Bands
end WeakUnits.Planar
