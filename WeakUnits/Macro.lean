module
public import WeakUnits.WireBlock

@[expose] public section

/-!
# Named contexts by contraction

Each member of a family of blocks is replaced by its own generator.
In particular a singleton outside the selected occurrences can be
given the name of that box. Expanding the holes is literal substitution
with identity whiskers. Exchange of the contracted histories can be
tested on the expanded schedules.
-/
namespace WeakUnits.Rewriting
open Line Orders
variable {P : Rules} {E B : Type} {d : E → Tile P}

theorem Plot.nil_iff {x y : Line P.Edge} {l : History P} :
    Plot d x [] l y ↔ l = [] ∧ x = y := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .nil _

theorem Plot.open_cons {x y : Line P.Edge} {l : History P} {a : E} {p : List E}
    (h : Plot d x (a::p) l y) :
    ∃ s z k, l = s::k ∧ Draw (d a) x s z ∧ Plot d z p k y := by
  cases h with
  | cons a t => exact ⟨_,_,_,rfl,a,t⟩

namespace Macro
variable (f : B → Block d)

abbrev rules : Rules where
  Edge := P.Edge
  Box := B
  input b := read (f b).lower
  output b := read (f b).upper
  positive b e := (f b).lower_ne (read_empty.mp e)
  coPositive b e := (f b).upper_ne (read_empty.mp e)

def tile (b : B) : Tile (rules f) where
  left := (f b).left
  rule := b
  lower := (f b).lower
  upper := (f b).upper
  src := rfl
  dst := rfl
  balance := (f b).balance

def expand (s : History (rules f)) : History P :=
  s.flatMap (fun a => frame a.left a.right (f a.rule).body)

def names (q : List B) : List E := q.flatMap (fun b => (f b).code)

variable {x y : Line P.Edge} {q r : List B} {s t : History (rules f)} {l : History P}

theorem contract (h : Plot d x (names f q) l y) :
    ∃ s, Plot (tile f) x q s y ∧ expand f s = l := by
  induction q generalizing x l with
  | nil =>
    cases h
    exact ⟨[],.nil _,rfl⟩
  | cons b q ih =>
    change Plot d x ((f b).code ++ names f q) l y at h
    obtain ⟨z,l',m,rfl,h',g⟩ := h.split
    obtain ⟨u,v,p,rfl,rfl,rfl⟩ := (f b).replay h'
    obtain ⟨t,a,rfl⟩ := ih g
    exact ⟨⟨read u,b,read v⟩::t,.cons (Draw.place (a := tile f b) u v p) a,rfl⟩

theorem substitute (h : Plot (tile f) x q s y) : Plot d x (names f q) (expand f s) y := by
  induction q generalizing x s with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Plot.nil_iff.mp h
    exact .nil _
  | cons i q ih =>
    obtain ⟨_,_,_,rfl,a,g⟩ := Plot.open_cons h
    obtain ⟨u,v,p,rfl,rfl,rfl⟩ := a.unpack
    change mass u = (f i).left at p
    have t := Interior.insert (P := P) (d := d) (u := u) (f i).inside p v
    have a' := ih g
    exact Plot.append (P := P) t a'

theorem group (b : B) (i : Nat) :
    (tile f b).covers i ↔ slice d (f b).code i ≠ [] :=
  ((f b).support i).trans hit_iff

theorem expand_slice (q : List B) (i : Nat) :
    slice d (names f q) i = (slice (tile f) q i).flatMap (fun b => slice d (f b).code i) := by
  induction q with
  | nil => rfl
  | cons b q ih =>
    change slice d ((f b).code ++ names f q) i = _
    rw [slice_append,ih]
    by_cases e : (tile f b).covers i
    · rw [slice_hit e,List.flatMap_cons]
    rw [slice_miss e,Classical.byContradiction (fun ne => e ((group f b i).mpr ne)),List.nil_append]

/-- Unique decoding of a list of nonempty words in pairwise disjoint
alphabets, including lists with repetitions. -/
theorem decode {F : B → List E} {r q : List B}
    (sep : ∀ a b, ∀ z ∈ F a, z ∈ F b → a = b)
    (u : ∀ a ∈ r, F a ≠ []) (v : ∀ b ∈ q, F b ≠ [])
    (e : r.flatMap F = q.flatMap F) : r = q := by
  induction r generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q =>
      exact False.elim (v b List.mem_cons_self (List.append_eq_nil_iff.mp e.symm).1)
  | cons a r ih =>
    cases q with
    | nil => exact False.elim (u a List.mem_cons_self (List.append_eq_nil_iff.mp e).1)
    | cons b q =>
      have same : a = b := by
        have ne := u a List.mem_cons_self
        have ne' := v b List.mem_cons_self
        rw [List.flatMap_cons,List.flatMap_cons] at e
        cases h : F a with
        | nil => exact False.elim (ne h)
        | cons x xs =>
          cases k : F b with
          | nil => exact False.elim (ne' k)
          | cons y ys =>
            rw [h,k,List.cons_append,List.cons_append] at e
            obtain rfl := (List.cons.inj e).1
            exact sep a b x (by rw [h]; exact List.mem_cons_self)
              (by rw [k]; exact List.mem_cons_self)
      subst b
      rw [List.flatMap_cons,List.flatMap_cons] at e
      exact congrArg (List.cons a) (ih (fun b h => u b (List.mem_cons_of_mem _ h))
        (fun b h => v b (List.mem_cons_of_mem _ h)) (List.append_cancel_left e))

theorem faithful (sep : ∀ a b, ∀ z ∈ (f a).code, z ∈ (f b).code → a = b) :
    Route (overlap d) (names f q) (names f r) ↔ Route (overlap (tile f)) q r := by
  rw [route_iff,route_iff,funext_iff,funext_iff]
  constructor
  · intro h i
    have k := h i
    rw [expand_slice,expand_slice] at k
    exact decode (F := fun b => slice d (f b).code i)
      (fun a b z p q => sep a b z (slice_mem.mp p).1 (slice_mem.mp q).1)
      (fun a p => (group f a i).mp (slice_mem.mp p).2)
      (fun a p => (group f a i).mp (slice_mem.mp p).2) k
  intro h i
  rw [expand_slice,expand_slice,h i]

theorem unique (sep : ∀ a b, ∀ z ∈ (f a).code, z ∈ (f b).code → a = b)
    (h : Plot (tile f) x q s y) (k : Plot (tile f) x r t y)
    (e : Route (overlap d) (names f q) (names f r)) : Exchange s t :=
  h.exchange_iff.mpr ⟨r,k,slices ((faithful f sep).mp e)⟩

end Macro
end WeakUnits.Rewriting
