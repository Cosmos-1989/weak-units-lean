module
public import WeakUnits.WordFree

@[expose] public section

/-!
# Integral coordinates on live wires

One unit of width is a gap, indexed by its left endpoint. The proof
budgets sufficient space before starting a finite history. New ports can
then be tiled by positive integral widths at every step, without changing
the width of any wire outside the step.
-/
namespace WeakUnits.Rewriting

structure Wire (E : Type) where
  label : E
  width : Nat
  pos : 0 < width

abbrev Line (E : Type) := List (Wire E)
namespace Line
variable {E : Type} {a b c d : Line E} {n : Nat}

def read (x : Line E) := x.map Wire.label
def mass (x : Line E) := (x.map Wire.width).sum

@[simp] theorem read_nil : read ([] : Line E) = [] := rfl
@[simp] theorem mass_nil : mass ([] : Line E) = 0 := rfl
@[simp] theorem read_cons (i : Wire E) : read (i::a) = i.label :: read a := rfl
@[simp] theorem mass_cons (i : Wire E) : mass (i::a) = i.width + mass a := by simp [mass]
@[simp] theorem read_append (a b : Line E) : read (a ++ b) = read a ++ read b := List.map_append
@[simp] theorem mass_append (a b : Line E) : mass (a ++ b) = mass a + mass b := by
  simp [mass]
@[simp] theorem read_length (a : Line E) : (read a).length = a.length := List.length_map _
@[simp] theorem read_empty : read a = [] ↔ a = [] := by simp [read]

theorem pos (h : a ≠ []) : 0 < mass a := by
  cases a with
  | nil => contradiction
  | cons w l =>
    rw [mass_cons]
    exact Nat.lt_of_lt_of_le w.pos (Nat.le_add_right _ _)

theorem zero (h : mass a = 0) : a = [] := Classical.byContradiction fun ne =>
  Nat.ne_of_lt (pos ne) h.symm

theorem cut {u v : List E} (e : read a = u ++ v) :
    ∃ b c, a = b ++ c ∧ read b = u ∧ read c = v := List.map_eq_append_iff.mp e

theorem gap (h : a ++ b = c ++ d) (e : mass a ≤ mass c) :
    ∃ mid, c = a ++ mid ∧ b = mid ++ d := by
  rcases List.append_eq_append_iff.mp h with p | ⟨i,rfl,rfl⟩
  · exact p
  rw [mass_append] at e
  obtain rfl := zero (a := i) (by omega)
  simp

theorem split_eq (h : a ++ b = c ++ d) (e : mass a = mass c) : a = c ∧ b = d := by
  obtain ⟨i,rfl,rfl⟩ := gap h (Nat.le_of_eq e)
  rw [mass_append] at e
  obtain rfl := zero (a := i) (by omega)
  simp

theorem cut_length {α : Type} {p q r s : List α} (h : p ++ q = r ++ s) (e : p.length ≤ r.length) :
    ∃ mid, r = p ++ mid ∧ q = mid ++ s := by
  rcases List.append_eq_append_iff.mp h with t | ⟨i,rfl,rfl⟩
  · exact t
  rw [List.length_append] at e
  have : i = [] := List.length_eq_zero_iff.mp (by omega)
  subst i
  simp

theorem by_length {α : Type} {p q r s : List α} (h : p ++ q = r ++ s) (e : p.length = r.length) :
    p = r ∧ q = s := by
  obtain ⟨i,rfl,rfl⟩ := cut_length h (Nat.le_of_eq e)
  rw [List.length_append] at e
  have : i = [] := List.length_eq_zero_iff.mp (by omega)
  subst i
  simp

theorem split_read (h : a ++ b = c ++ d) (e : read a = read c) : a = c ∧ b = d :=
  by_length h (by simpa using congrArg List.length e)

def Thick (n : Nat) (x : Line E) : Prop := ∀ i ∈ x, n ≤ i.width

theorem Thick.weaken {m : Nat} (h : Thick n a) (e : m ≤ n) : Thick m a :=
  fun i k => Nat.le_trans e (h i k)

theorem Thick.le (h : Thick n a) (p : a ≠ []) : n ≤ mass a := by
  cases a with
  | nil => contradiction
  | cons w l =>
    rw [mass_cons]
    exact Nat.le_trans (h w List.mem_cons_self) (Nat.le_add_right _ _)

@[simp] theorem thick_append : Thick n (a ++ b) ↔ Thick n a ∧ Thick n b := by
  simp only [Thick,List.forall_mem_append]

def uniform (n : Nat) (x : List E) : Line E :=
  x.map (fun t => ⟨t,n+1,Nat.zero_lt_succ _⟩)

@[simp] theorem read_uniform (n : Nat) (x : List E) : read (uniform n x) = x := by
  induction x <;> simp_all [uniform,read]

theorem thick_uniform (n : Nat) (x : List E) : Thick n (uniform n x) := by
  intro i h
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  exact Nat.le_succ _

theorem fill {x : List E} (ne : x ≠ []) {m : Nat} (h : n+1 + mass (uniform n x.tail) ≤ m) :
    ∃ a : Line E, read a = x ∧ mass a = m ∧ Thick n a := by
  cases x with
  | nil => contradiction
  | cons e l =>
    change n + 1 + mass (uniform n l) ≤ m at h
    let w : Wire E := ⟨e,m - mass (uniform n l),by omega⟩
    refine ⟨w :: uniform n l,by simp [w],?_,?_⟩
    · rw [mass_cons]
      exact Nat.sub_add_cancel (by omega)
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · simp only [w]; omega
      exact thick_uniform _ _ _ hi

end Line
end WeakUnits.Rewriting
