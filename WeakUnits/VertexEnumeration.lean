module
public import WeakUnits.OrdinalVertices

@[expose] public section

/-! # Enumerating the vertices obtained by adding one copy at each image value -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
namespace Ordinal
noncomputable section
variable {l t d : Nat}

structure Ranking (A : Type) (key : A → Nat) where
  size : Nat
  rank : A → Vtx size
  decode : Vtx size → A
  left : ∀ i, decode (rank i) = i
  right : ∀ i, rank (decode i) = i
  order : ∀ i j, rank i < rank j ↔ key i < key j

theorem ranked {A : Type} (key : A → Nat) (one : A) (h : Function.Injective key)
    (n : Nat) (b : ∀ x, key x ≤ n) : Nonempty (Ranking A key) := by
  obtain ⟨s,f,u,d⟩ := Runs.enumerate n (fun i => ∃ x, key x = i)
    ⟨_,one,rfl⟩ (by rintro _ ⟨x,rfl⟩; exact b x)
  have e (x) : ∃ i : Vtx s, (atVertex f i).val = key x := by
    obtain ⟨j,l,v⟩ := (d _).mpr ⟨x,rfl⟩
    exact ⟨⟨j,Nat.lt_succ_of_le l⟩,v⟩
  have a (i : Vtx s) : ∃ x, key x = (atVertex f i).val :=
    (d _).mp (Runs.occurs _ _ _)
  let r := fun x => (e x).choose
  let g := fun i => (a i).choose
  have er (x) : (atVertex f (r x)).val = key x := (e x).choose_spec
  have eg (i) : key (g i) = (atVertex f i).val := (a i).choose_spec
  refine ⟨s,r,g,fun x => h ((eg _).trans (er x)),fun i => ?_,fun i j => ?_⟩
  · exact Fin.ext (u.mono (hi := Nat.le_of_lt_succ (r (g i)).isLt) (hj := Nat.le_of_lt_succ i.isLt)
      ((er _).trans (eg _)))
  rw [← er i,← er j]
  exact ⟨fun h => lt u h,fun h => reflect f h⟩

abbrev Copies (m n : Nat) := Vtx m ⊕ Vtx n

def group (p : Arrow m n) : Copies m n → Vtx n
  | .inl i => atVertex p i
  | .inr j => j

def position : Copies m n → Nat
  | .inl i => i.val + 1
  | .inr _ => 0

def key (p : Arrow m n) (x : Copies m n) :=
  (group p x).val * (m+2) + position x

theorem block_le (p : Arrow m n) (x : Copies m n) :
    key p x < ((group p x).val + 1) * (m+2) := by
  have h : position x < m+2 := by cases x <;> simp only [position] <;> omega
  unfold key
  rw [Nat.succ_mul]
  omega

theorem earlier (p : Arrow m n) {x y : Copies m n} (h : group p x < group p y) :
    key p x < key p y :=
  Nat.lt_of_lt_of_le (block_le p x)
    (Nat.le_trans (Nat.mul_le_mul_right (m+2) h) (Nat.le_add_right _ _))

theorem inject_key (p : Arrow m n) : Function.Injective (key p) := by
  intro x y e
  have t : group p x = group p y := by
    rcases Nat.lt_trichotomy (group p x).val (group p y).val with h|h|h
    · exact (Nat.ne_of_lt (earlier p (x := x) (y := y) h) e).elim
    · exact Fin.ext h
    exact (Nat.ne_of_lt (earlier p (x := y) (y := x) h) e.symm).elim
  unfold key at e
  rw [t] at e
  have g := Nat.add_left_cancel e
  cases x <;> cases y <;> simp only [position,group] at g t
  · exact congrArg Sum.inl (Fin.ext (Nat.succ.inj g))
  · contradiction
  · contradiction
  exact congrArg Sum.inr t

def order (p : Arrow m n) : Ranking (Copies m n) (key p) :=
  Classical.choice (ranked (key p) (.inl 0) (inject_key p) ((n+1)*(m+2)) fun x =>
    Nat.le_trans (Nat.le_of_lt (block_le p x))
      (Nat.mul_le_mul_right _ (group p x).isLt))

end
end Ordinal
end Unital

end Positive
end WeakUnits.Theta
