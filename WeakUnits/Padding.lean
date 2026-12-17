module
public import Std

@[expose] public section

/-!
# Unary padding and proper cuts

The combinatorial part of the two prisms and final cone in the unary
padding lemma. We project away the protected arm stacks. The remaining
data are the old boxes, the unprotected wires, and their incidence.
An exterior input can be represented by an extra source in `base`.
Heights are expressed in units of D. This model does not assert that
a schedule lifts to a pure expression modulo interchange.
-/

namespace WeakUnits.Padding

/-- No unprotected wire ends at α or starts at β. -/
structure Frame (B W : Type) where
  r : Nat
  α : B
  β : B
  different : α ≠ β
  src : W → B
  dst : W → B
  base : B → Prop
  noIn : ∀ w, dst w ≠ α
  noOut : ∀ w, src w ≠ β
  external : ∀ w, ¬ base (dst w)
  internal : ¬ base β

variable {B W : Type} (F : Frame B W)

/-- The rank is the original box count below a proper cut, including
protected boxes that may disappear in the projection. -/
structure Cut where
  side : B → Prop
  i : Nat
  pos : 0 < i
  proper : i < F.r
  closed : ∀ w, side (F.dst w) → side (F.src w)
  order : side F.β → side F.α
  ground : ∀ b, F.base b → side b

/-- A wire crosses the cut if it has been produced but not consumed. -/
def Cross (s : B → Prop) (w : W) : Prop := s (F.src w) ∧ ¬ s (F.dst w)

/-- Nested old cuts in a pure flag never share an unchanged wire. -/
structure Flag (x y : Cut F) : Prop where
  grows : x.i < y.i
  incl : ∀ b, x.side b → y.side b
  pure : ∀ w, Cross F x.side w → ¬ Cross F y.side w

/-- Only crossing heights are used. -/
structure Slice (B W : Type) where
  side : B → Prop
  h : W → Nat

/-- Midpoint height, in multiples of the reserve D. -/
def M : Nat := 10 * (F.r + 2)

/-- A projected ideal with strictly interior heights. -/
structure Legal (s : Slice B W) : Prop where
  closed : ∀ w, s.side (F.dst w) → s.side (F.src w)
  reserve : ∀ w, 0 < s.h w ∧ s.h w < 2 * M F

/-- At least one unit of padding remains on every persistent wire. -/
structure Before (s t : Slice B W) : Prop where
  incl : ∀ b, s.side b → t.side b
  gap : ∀ w, Cross F s.side w → Cross F t.side w → s.h w < t.h w

/-- A prism edge or a degeneracy at a switch. -/
def Step (s t : Slice B W) : Prop := s = t ∨ Before F s t

/-- Place each cut at the middle of every padded wire. -/
def old (x : Cut F) : Slice B W := ⟨x.side, fun _ => M F⟩

open Classical in
/-- First prism. Delete β and increase the input heights of β with rank. -/
noncomputable def lower (x : Cut F) : Slice B W :=
  ⟨fun b => x.side b ∧ b ≠ F.β,
   fun w => if x.side F.β then
     if F.dst w = F.β then M F + x.i + 1 else M F - 1
   else M F⟩

open Classical in
/-- Second prism. Insert α and start its output heights below the midpoint. -/
noncomputable def raiseCut (x : Cut F) : Slice B W :=
  ⟨fun b => (lower F x).side b ∨ b = F.α,
   fun w => if x.side F.α then (lower F x).h w
     else if F.src w = F.α then M F - (F.r + 2 - x.i) else M F + 1⟩

/-- Common predecessor of the raised cuts. Only α and exterior inputs lie below it. -/
def cone : Slice B W :=
  ⟨fun b => F.base b ∨ b = F.α, fun _ => M F - (F.r + 4)⟩

variable {F} {x y : Cut F}

theorem before_trans {s t u : Slice B W} (h : Before F s t) (k : Before F t u) :
    Before F s u := by
  refine ⟨fun b hb => k.incl b (h.incl b hb), ?_⟩
  intro w hs hu
  have ht : Cross F t.side w := ⟨h.incl _ hs.1, fun a => hu.2 (k.incl _ a)⟩
  exact Nat.lt_trans (h.gap w hs ht) (k.gap w ht hu)

theorem step_trans {s t u : Slice B W} (h : Step F s t) (k : Step F t u) :
    Step F s u := by
  rcases h with rfl | h
  · exact k
  rcases k with rfl | k
  · exact Or.inr h
  exact Or.inr (before_trans h k)

theorem old_flag (f : Flag F x y) : Before F (old F x) (old F y) :=
  ⟨f.incl, fun w a b => (f.pure w a b).elim⟩

/-- A persistent wire in the first prism must now feed β. -/
theorem newly_exposed (f : Flag F x y) (w : W)
    (a : Cross F (lower F x).side w) (b : Cross F (lower F y).side w) :
    F.dst w = F.β ∧ y.side F.β := by
  have h : y.side (F.dst w) := by
    apply Classical.byContradiction
    intro hn
    exact f.pure w ⟨a.1.1, fun d => hn (f.incl _ d)⟩ ⟨b.1.1, hn⟩
  have e : F.dst w = F.β := Classical.byContradiction fun ne => b.2 ⟨h, ne⟩
  exact ⟨e, e ▸ h⟩

theorem lower_flag (f : Flag F x y) : Before F (lower F x) (lower F y) := by
  refine ⟨fun b h => ⟨f.incl b h.1, h.2⟩, ?_⟩
  intro w a b
  obtain ⟨e, hy⟩ := newly_exposed f w a b
  have hi := f.grows
  simp only [lower, hy, e, ite_true]
  split <;> omega

theorem raise_flag (f : Flag F x y) : Before F (raiseCut F x) (raiseCut F y) := by
  refine ⟨fun b h => Or.imp (fun s => (lower_flag f).incl b s) id h, ?_⟩
  intro w a b
  by_cases hx : x.side F.α
  · have hy := f.incl _ hx
    have aux (z : Cut F) (h : z.side F.α) (p : Cross F (raiseCut F z).side w) :
        Cross F (lower F z).side w := by
      refine ⟨?_, fun d => p.2 (Or.inl d)⟩
      rcases p.1 with u | u
      · exact u
      · rw [u]
        exact ⟨h, F.different⟩
    simp only [raiseCut, hx, hy, ite_true]
    exact (lower_flag f).gap w (aux x hx a) (aux y hy b)
  have hi := f.grows
  have hr := y.proper
  have hp := y.pos
  by_cases e : F.src w = F.α
  · simp only [raiseCut, hx, e, ite_false, ite_true, lower, M]
    repeat' split
    all_goals omega
  · have aux (z : Cut F) (p : Cross F (raiseCut F z).side w) :
        Cross F (lower F z).side w :=
      ⟨Or.resolve_right p.1 e, fun d => p.2 (Or.inl d)⟩
    obtain ⟨d, hy⟩ := newly_exposed f w (aux x a) (aux y b)
    simp only [raiseCut, hx, e, ite_false, y.order hy, ite_true, lower, hy, d]
    omega

theorem lower_switch (x : Cut F) : Step F (lower F x) (old F x) := by
  by_cases h : x.side F.β
  · right
    refine ⟨fun _ b => b.1, ?_⟩
    intro w _ k
    have ne : F.dst w ≠ F.β := fun e => k.2 (show x.side (F.dst w) from e.symm ▸ h)
    simp only [lower, old, h, ne, ite_true, ite_false, M]
    omega
  · left
    have hs : (fun b => x.side b ∧ b ≠ F.β) = x.side :=
      funext fun b => propext ⟨And.left, fun a => ⟨a, fun e => h (e ▸ a)⟩⟩
    simp only [lower, old, hs, h, ite_false]

theorem raise_switch (x : Cut F) : Step F (lower F x) (raiseCut F x) := by
  by_cases h : x.side F.α
  · left
    have hs : (fun b => (lower F x).side b ∨ b = F.α) = (lower F x).side :=
      funext fun b => propext ⟨fun q => q.elim id (fun e => by rw [e]; exact ⟨h, F.different⟩), Or.inl⟩
    simp only [raiseCut, hs, h, ite_true]
  · right
    refine ⟨fun _ b => Or.inl b, ?_⟩
    intro w k _
    have ne : F.src w ≠ F.α := fun e => h (e ▸ k.1.1)
    have nβ : ¬x.side F.β := fun a => h (x.order a)
    simp only [raiseCut, lower, h, nβ, ne, ite_false]
    omega

theorem cone_before (x : Cut F) : Before F (cone F) (raiseCut F x) := by
  refine ⟨fun b h => Or.imp (fun s => ⟨x.ground b s, fun e => F.internal (e ▸ s)⟩) id h, ?_⟩
  intro w _ _
  simp only [cone, raiseCut, lower, M]
  repeat' split
  all_goals omega

theorem old_legal (x : Cut F) : Legal F (old F x) := by
  refine ⟨x.closed, ?_⟩
  intro w
  simp only [old, M]
  omega

theorem lower_legal (x : Cut F) : Legal F (lower F x) := by
  refine ⟨fun w a => ⟨x.closed w a.1, F.noOut w⟩, ?_⟩
  intro w
  have hr := x.proper
  simp only [lower, M]
  repeat' split
  all_goals omega

theorem raise_legal (x : Cut F) : Legal F (raiseCut F x) := by
  refine ⟨fun w a => Or.inl ((lower_legal x).closed w (Or.resolve_right a (F.noIn w))), ?_⟩
  intro w
  have hr := x.proper
  simp only [raiseCut, lower, M]
  repeat' split
  all_goals omega

theorem cone_legal (F : Frame B W) : Legal F (cone F) := by
  refine ⟨fun w a => ((Or.resolve_left a (F.external w)) |> F.noIn w).elim, ?_⟩
  intro w
  simp only [cone, M]
  omega

/-- Both changes of cuts send every prism simplex to a flag.
The two lists may overlap at the switch vertex. The third flag
is the cone on the entire raised back face. -/
theorem prisms (u v : List (Cut F)) (hu : u.Pairwise (Flag F)) (hv : v.Pairwise (Flag F))
    (h : ∀ a ∈ u, ∀ b ∈ v, a = b ∨ Flag F a b) :
    (u.map (lower F) ++ v.map (old F)).Pairwise (Step F) ∧
    (u.map (lower F) ++ v.map (raiseCut F)).Pairwise (Step F) ∧
    (cone F :: v.map (raiseCut F)).Pairwise (Step F) := by
  have lo : (u.map (lower F)).Pairwise (Step F) :=
    List.pairwise_map.mpr (hu.imp fun f => Or.inr (lower_flag f))
  have hi : (v.map (raiseCut F)).Pairwise (Step F) :=
    List.pairwise_map.mpr (hv.imp fun f => Or.inr (raise_flag f))
  have bridge (a b : Cut F) (ha : a ∈ u) (hb : b ∈ v) :
      Step F (lower F a) (lower F b) := by
    rcases h a ha b hb with rfl | f
    · exact Or.inl rfl
    exact Or.inr (lower_flag f)
  refine ⟨List.pairwise_append.mpr ⟨lo, List.pairwise_map.mpr
    (hv.imp fun f => Or.inr (old_flag f)), ?_⟩,
    List.pairwise_append.mpr ⟨lo, hi, ?_⟩, List.pairwise_cons.mpr ⟨?_, hi⟩⟩
  · intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact step_trans (bridge x y hx hy) (lower_switch y)
  · intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact step_trans (bridge x y hx hy) (raise_switch y)
  · intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact Or.inr (cone_before x)

/-- All four wire allocations have the required reserve D.
Heights are scaled by D before the schedule is performed. -/
theorem reserves {s t : Slice B W} (a : Legal F s) (b : Legal F t)
    (h : Before F s t) (w : W) (D : Nat) :
    (Cross F s.side w → Cross F t.side w → D ≤ t.h w * D - s.h w * D) ∧
    D ≤ 2 * M F * D - s.h w * D ∧
    D ≤ t.h w * D ∧ D ≤ 2 * M F * D := by
  have aux (i j : Nat) (p : i < j) : D ≤ j * D - i * D := by
    have hh := Nat.mul_le_mul_right D (show i+1 ≤ j from p)
    rw [Nat.add_mul, Nat.one_mul] at hh
    omega
  refine ⟨fun hs ht => aux _ _ (h.gap w hs ht), aux _ _ (a.reserve w).2, ?_, ?_⟩
  · simpa using Nat.mul_le_mul_right D (show 1 ≤ t.h w from (b.reserve w).1)
  · simpa using Nat.mul_le_mul_right D (show 1 ≤ 2 * M F from by unfold M; omega)

/-- Any branch of a balanced binary splitting tree of depth at most m
retains 32 letters. Both rounded halves are allowed. -/
inductive Split : Nat → Nat → Nat → Prop where
  | stop {n m : Nat} : Split m n n
  | down {n m k : Nat} : Split m (n / 2) k → Split (m+1) n k
  | up {n m k : Nat} : Split m (n - n / 2) k → Split (m+1) n k

theorem split_bound {n m k : Nat} (h : Split m n k) (d : 32 * 2^m ≤ n) : 32 ≤ k := by
  induction h with
  | @stop n m =>
    have hp : 0 < 2 ^ m := Nat.pow_pos (by decide)
    omega
  | down _ ih =>
    apply ih
    rw [Nat.pow_succ, ←Nat.mul_assoc] at d
    omega
  | up _ ih =>
    apply ih
    rw [Nat.pow_succ, ←Nat.mul_assoc] at d
    omega

/-- A weak step between two legal projected slices. -/
def Arrow (F : Frame B W) (s t : Slice B W) : Prop := Legal F s ∧ Legal F t ∧ Step F s t

/-- A local system on the legal projected slices. Values can vary
with the slice. Only functoriality and invertibility are required. -/
structure Transport (F : Frame B W) where
  fiber : Slice B W → Type
  act : ∀ {s t}, Arrow F s t → fiber s → fiber t
  inv : ∀ {s t}, Arrow F s t → fiber t → fiber s
  left : ∀ {s t} (a : Arrow F s t) v, inv a (act a v) = v
  right : ∀ {s t} (a : Arrow F s t) v, act a (inv a v) = v
  comp : ∀ {s t u} (a : Arrow F s t) (b : Arrow F t u) (c : Arrow F s u) v,
    act b (act a v) = act c v

/-- A transport around a zigzag of old cuts, pushed to their midpoint heights. -/
inductive Walk (T : Transport F) (x : Cut F) (a : T.fiber (old F x)) :
    (y : Cut F) → T.fiber (old F y) → Prop where
  | nil : Walk T x a x a
  | next {y z : Cut F} {b} : Walk T x a y b → Flag F y z →
      ∀ e : Arrow F (old F y) (old F z), Walk T x a z (T.act e b)
  | prev {y z : Cut F} {b} : Walk T x a y b → Flag F z y →
      ∀ e : Arrow F (old F z) (old F y), Walk T x a z (T.inv e b)

theorem arrow_trans {s t u : Slice B W} (a : Arrow F s t) (b : Arrow F t u) : Arrow F s u :=
  ⟨a.1, b.2.1, step_trans a.2.2 b.2.2⟩

theorem midpoint_arrow (f : Flag F x y) : Arrow F (old F x) (old F y) :=
  ⟨old_legal x, old_legal y, Or.inr (old_flag f)⟩

theorem bridge₁ (x : Cut F) : Arrow F (lower F x) (old F x) :=
  ⟨lower_legal x, old_legal x, lower_switch x⟩

theorem bridge₂ (x : Cut F) : Arrow F (lower F x) (raiseCut F x) :=
  ⟨lower_legal x, raise_legal x, raise_switch x⟩

theorem apex (x : Cut F) : Arrow F (cone F) (raiseCut F x) :=
  ⟨cone_legal F, raise_legal x, Or.inr (cone_before x)⟩

variable (T : Transport F)

/-- Transport from the cone vertex back to an old cut along the two prisms. -/
noncomputable def potential (x : Cut F) (a : T.fiber (cone F)) : T.fiber (old F x) :=
  T.act (bridge₁ x) (T.inv (bridge₂ x) (T.act (apex x) a))

theorem potential_natural (f : Flag F x y) (e : Arrow F (old F x) (old F y))
    (a : T.fiber (cone F)) : T.act e (potential T x a) = potential T y a := by
  have b : Arrow F (lower F x) (lower F y) :=
    ⟨lower_legal x, lower_legal y, Or.inr (lower_flag f)⟩
  have c : Arrow F (raiseCut F x) (raiseCut F y) :=
    ⟨raise_legal x, raise_legal y, Or.inr (raise_flag f)⟩
  unfold potential
  rw [T.comp _ _ (arrow_trans b (bridge₁ y)), ← T.comp b (bridge₁ y)]
  apply congrArg (T.act (bridge₁ y))
  apply Function.LeftInverse.injective (show Function.LeftInverse (T.inv (bridge₂ y))
      (T.act (bridge₂ y)) from T.left _)
  rw [T.right, T.comp _ _ (arrow_trans (bridge₂ x) c), ← T.comp (bridge₂ x) c,
      T.right, T.comp _ _ (apex y)]

theorem potential_onto (x : Cut F) : Function.Surjective (potential T x) := by
  intro a
  refine ⟨T.inv (apex x) (T.act (bridge₂ x) (T.inv (bridge₁ x) a)), ?_⟩
  unfold potential
  rw [T.right, T.left, T.right]

/-- Every pulled-back edge loop acts trivially, including loops with reverse edges. -/
theorem null_loop (x : Cut F) {a b : T.fiber (old F x)} (h : Walk T x a x b) : b = a := by
  have aux (u : T.fiber (cone F)) (y : Cut F) (v : T.fiber (old F y))
      (p : Walk T x (potential T x u) y v) : v = potential T y u := by
    induction p with
    | nil => rfl
    | next _ f e ih =>
      rw [ih, potential_natural T f]
    | prev _ f e ih =>
      rw [ih, ← potential_natural T f e, T.left]
  obtain ⟨u, rfl⟩ := potential_onto T x a
  exact aux u x b h

namespace Square

/-! The example with A, J, D on the middle strand. A rank-one
flag is Lₖ < Rᵢ, and its barycentric vertex represents Tᵢₖ. -/

/-- Nine boxes plus two sentinels for the exterior. -/
inductive Box where
  | source | A | J | D | B₁ | B₂ | B₃ | C₁ | C₂ | C₃ | sink
  deriving DecidableEq

/-- Unprotected wires in the square example. -/
inductive Wire where
  | aj | jd | ac | cc₁ | cc₂ | co | ib | bb₁ | bb₂ | bd

open Box Wire

/-- Producer of each of the ten unprotected wires. -/
def start : Wire → Box
  | aj => A | jd => J | ac => A | cc₁ => C₁ | cc₂ => C₂
  | co => C₃ | ib => source | bb₁ => B₁ | bb₂ => B₂ | bd => B₃

/-- Consumer of each of the ten unprotected wires. -/
def finish : Wire → Box
  | aj => J | jd => D | ac => C₁ | cc₁ => C₂ | cc₂ => C₃
  | co => sink | ib => B₁ | bb₁ => B₂ | bb₂ => B₃ | bd => D

/-- Nine old boxes, with protected branches A and D. -/
def diagram : Frame Box Wire where
  r := 9
  α := A
  β := D
  different := by decide
  src := start
  dst := finish
  base := fun b => b = source
  noIn := by intro w; cases w <;> decide
  noOut := by intro w; cases w <;> decide
  external := by intro w; cases w <;> decide
  internal := by decide

/-- The false and true indices select 1 and 2 respectively. -/
def leftSide (k : Bool) : Box → Prop
  | source | A | B₁ => True
  | B₂ => k = true
  | _ => False

/-- The second cut after i successive C operations. -/
def rightSide (i : Bool) : Box → Prop
  | source | A | J | B₁ | B₂ | B₃ | C₁ => True
  | C₂ => i = true
  | _ => False

/-- First cut of the three-row presentation. -/
def L (k : Bool) : Cut diagram where
  side := leftSide k
  i := if k then 3 else 2
  pos := by cases k <;> decide
  proper := by cases k <;> decide
  closed := by intro w; cases w <;> simp [leftSide, diagram, start, finish]
  order := by simp [leftSide, diagram]
  ground := by intro b h; change b = source at h; subst b; trivial

/-- Second cut of the three-row presentation. -/
def R (i : Bool) : Cut diagram where
  side := rightSide i
  i := if i then 7 else 6
  pos := by cases i <;> decide
  proper := by cases i <;> decide
  closed := by intro w; cases w <;> simp [rightSide, diagram, start, finish]
  order := by simp [rightSide, diagram]
  ground := by intro b h; change b = source at h; subst b; trivial

theorem edge (k i : Bool) : Flag diagram (L k) (R i) where
  grows := by cases k <;> cases i <;> decide
  incl := by intro b; cases b <;> simp [L, R, leftSide, rightSide]
  pure := by
    intro w
    cases w <;> simp [L, R, Cross, leftSide, rightSide, diagram, start, finish]

/-- The boundary strands force A to lie below every proper cut and D
above it. Even on this enlarged vertex set there are no triangles. -/
def Inside (x : Cut diagram) := x.side A ∧ ¬x.side D

theorem height_one (x y z : Cut diagram) (a : Inside x) (b : Inside y) (c : Inside z)
    (p : Flag diagram x y) (q : Flag diagram y z) : False := by
  have h : y.side J := by
    apply Classical.byContradiction
    intro hn
    exact p.pure aj ⟨a.1, fun d => hn (p.incl _ d)⟩ ⟨b.1, hn⟩
  exact q.pure jd ⟨h, b.2⟩ ⟨q.incl _ h, c.2⟩

open Classical in
/-- Integer edge label detecting the first segment of the square cycle. -/
noncomputable def weight (x y : Cut diagram) : Int :=
  if ¬ x.side B₂ ∧ ¬ y.side C₂ then 1 else 0

/-- The 1-cochain is closed on every triangle but cannot be a
difference of vertex values. Its period on the four edges is one. -/
theorem nonexact :
    (∀ x y z, Inside x → Inside y → Inside z →
      Flag diagram x y → Flag diagram y z → weight x z = weight x y + weight y z) ∧
    ¬ ∃ p : Cut diagram → Int, ∀ x y, Inside x → Inside y →
        Flag diagram x y → weight x y = p y - p x := by
  refine ⟨fun x y z a b c f g => (height_one x y z a b c f g).elim, ?_⟩
  rintro ⟨p, h⟩
  have H (k i : Bool) := h (L k) (R i) ⟨trivial, id⟩ ⟨trivial, id⟩ (edge k i)
  have a := H false false
  have b := H true false
  have c := H true true
  have d := H false true
  simp [weight, L, R, leftSide, rightSide] at a b c d
  omega

/-- The very same square has identity holonomy in every local system
pulled back from padded slices. -/
theorem padded_cycle (S : Transport diagram) (a : S.fiber (old diagram (L false))) :
    S.inv (midpoint_arrow (edge false true))
      (S.act (midpoint_arrow (edge true true))
        (S.inv (midpoint_arrow (edge true false))
          (S.act (midpoint_arrow (edge false false)) a))) = a := by
  apply null_loop S (L false)
  exact .prev (.next (.prev (.next .nil (edge false false) _) (edge true false) _)
    (edge true true) _) (edge false true) _

end Square

namespace Measure

/-- A profile records candidate pairs of extremal branches and their arm counts.
For a branchless diagram use one dummy candidate of count zero. -/
structure Profile where
  branches : Nat
  total : Nat
  Pair : Type
  count : Pair → Nat
  best : Pair
  least : ∀ p, count best ≤ count p

/-- The lexicographic measure (b,p,t) of the paper. -/
def rank (a : Profile) : Nat × Nat × Nat := (a.branches, a.count a.best, a.total)

/-- Strict descent allows growth in total size once the protected count drops. -/
def Smaller : Profile → Profile → Prop :=
  InvImage (Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt)) rank

theorem wf : WellFounded Smaller :=
  InvImage.wf rank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf

theorem criterion {a b : Profile} : Smaller a b ↔
    a.branches < b.branches ∨ (a.branches = b.branches ∧
      (a.count a.best < b.count b.best ∨
        (a.count a.best = b.count b.best ∧ a.total < b.total))) := by
  have aux {i j : Nat} {α : Type} {s t : α} {R : α → α → Prop} :
      Prod.Lex Nat.lt R (i,s) (j,t) ↔ i < j ∨ i = j ∧ R s t := by
    constructor
    · intro h
      cases h with
      | left _ _ p => exact Or.inl p
      | right _ p => exact Or.inr ⟨rfl, p⟩
    · rintro (h | ⟨rfl,h⟩)
      · exact Prod.Lex.left _ _ h
      · exact Prod.Lex.right _ h
  change Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (a.branches, a.count a.best, a.total)
    (b.branches, b.count b.best, b.total) ↔ _
  rw [aux, aux]
  rfl

theorem trans {a b c : Profile} (h : Smaller a b) (g : Smaller b c) : Smaller a c := by
  rw [criterion] at *
  omega

/-- Ordinary restrictions discard boxes. If every branch survives, each pair
of the parent has a counterpart with no longer external stacks. -/
structure Restrict (a b : Profile) : Prop where
  branches : a.branches ≤ b.branches
  loss : a.total < b.total
  shorter : a.branches = b.branches → ∀ p : b.Pair, ∃ q : a.Pair, a.count q ≤ b.count p

theorem descent {a b : Profile} (h : Restrict a b) : Smaller a b := by
  apply criterion.mpr
  have l := h.loss
  have e := h.branches
  by_cases k : a.branches = b.branches
  · obtain ⟨q, d⟩ := h.shorter k b.best
    have t := a.least q
    omega
  omega

theorem iterated {a b : Profile} (h : Relation.TransGen Restrict a b) : Smaller a b := by
  induction h with
  | single f => exact descent f
  | tail _ f ih => exact trans ih (descent f)

/-- The original minimizing pair stays unchanged, and no new candidate
has a smaller count. No bound on the number of new boxes is imposed. -/
structure Protect (w padded : Profile) where
  branches : padded.branches = w.branches
  pair : padded.Pair
  same : padded.count pair = w.count w.best
  other : ∀ q : padded.Pair, ∃ p : w.Pair, w.count p ≤ padded.count q

theorem minimum_preserved {w q : Profile} (h : Protect w q) :
    q.count q.best = w.count w.best := by
  obtain ⟨p, hp⟩ := h.other q.best
  have a := w.least p
  have b := q.least h.pair
  have c := h.same
  omega

/-- After a first proper end cut, strict loss on just the protected pair
suffices for every further restriction. -/
theorem padded_factor {w q a b : Profile} (h : Protect w q) (r : Restrict a q)
    (loss : a.branches = q.branches → ∃ p : a.Pair, a.count p < q.count h.pair)
    (further : b = a ∨ Relation.TransGen Restrict b a) : Smaller b w := by
  have step : Smaller a w := by
    apply criterion.mpr
    have e := h.branches
    have m := h.same
    have n := r.branches
    by_cases k : a.branches = q.branches
    · obtain ⟨p,hp⟩ := loss k
      have l := a.least p
      omega
    omega
  rcases further with rfl | f
  · exact step
  exact trans (iterated f) step

end Measure

namespace Allocation

/-- Lengths of successive portions of one unprotected wire. In the
paper's fixed schedule one takes k = 8. -/
def Fits (k : Nat) (xs : List Nat) := ∀ x ∈ xs, k ≤ x

/-- A finite sequence of legal changes of a single intermediate height.
Each elementary transfer moves one letter across one row boundary. -/
inductive Moves (k : Nat) : List Nat → List Nat → Prop where
  | nil : Moves k [] []
  | cons {a : Nat} {s t : List Nat} : k ≤ a → Moves k s t → Moves k (a :: s) (a :: t)
  | one {a b : Nat} {s : List Nat} : k ≤ a → k ≤ b → Fits k s →
      Moves k ((a+1) :: b :: s) (a :: (b+1) :: s)
  | symm {s t : List Nat} : Moves k s t → Moves k t s
  | trans {s t u : List Nat} : Moves k s t → Moves k t u → Moves k s u

variable {k a b : Nat} {s t : List Nat}

theorem fits_cons : Fits k (a :: s) ↔ k ≤ a ∧ Fits k s := by
  simp [Fits]

theorem fixed (p : Fits k s) : Moves k s s := by
  induction s with
  | nil => exact .nil
  | cons a s ih =>
    obtain ⟨q,r⟩ := fits_cons.mp p
    exact .cons q (ih r)

theorem drain (p : k ≤ a) (q : k ≤ b) (r : Fits k s) :
    Moves k (a :: b :: s) (k :: (b + (a - k)) :: s) := by
  induction p generalizing b with
  | refl =>
    rw [Nat.sub_self, Nat.add_zero]
    exact .cons (Nat.le_refl _) (.cons q (fixed r))
  | @step a h ih =>
    have ha : k ≤ a := h
    have e : b + (a + 1 - k) = b + 1 + (a - k) := by omega
    rw [e]
    exact .trans (.one h q r) (ih (b := b+1) (by omega))

/-- The fixed-order allocation graph is connected for any common lower
bound on portion lengths. Every intermediate allocation has integral
portions bounded below by the same constant. -/
theorem connected (p : Fits k s) (q : Fits k t)
    (n : s.length = t.length) (m : s.sum = t.sum) : Moves k s t := by
  induction hlen : s.length generalizing s t with
  | zero =>
    have hnil : s = [] := List.eq_nil_of_length_eq_zero hlen
    subst s
    cases t with
    | nil => exact .nil
    | cons => simp at n
  | succ j ih =>
    obtain _ | ⟨a, s⟩ := s
    · simp at hlen
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    obtain ⟨ha, hs⟩ := fits_cons.mp p
    cases t with
    | nil => simp at n
    | cons b t =>
      obtain ⟨hb, ht⟩ := fits_cons.mp q
      simp only [List.length_cons, Nat.succ.injEq] at n
      simp only [List.sum_cons] at m
      cases s with
      | nil =>
        cases t with
        | nil =>
          simp at m
          subst b
          exact .cons ha .nil
        | cons => simp at n
      | cons c s =>
        cases t with
        | nil => simp at n
        | cons d t =>
          obtain ⟨hc, ps⟩ := fits_cons.mp hs
          obtain ⟨hd, pt⟩ := fits_cons.mp ht
          have H : Moves k ((c + (a-k)) :: s) ((d + (b-k)) :: t) := by
            apply ih (fits_cons.mpr ⟨by omega, ps⟩) (fits_cons.mpr ⟨by omega, pt⟩)
            · exact n
            · simp only [List.sum_cons] at *
              omega
            · exact hlen
          exact .trans (drain ha hc ps)
            (.trans (.cons (Nat.le_refl _) H) (.symm (drain hb hd pt)))

end Allocation
end WeakUnits.Padding
