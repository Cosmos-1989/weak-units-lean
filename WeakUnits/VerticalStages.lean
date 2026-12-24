module
public import WeakUnits.UnaryBands

@[expose] public section

/-! # Concatenation of possibly empty vertical stages with a zero for unmatched boundaries -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {G : U.Ends → Type} {x y z t r s u v a b c f g l m : Tile G}

open Band

inductive Stage (G : U.Ends → Type)
  | blank
  | cell (value : Tile G)
  | failed

namespace Stage
variable {a b c : Stage G}

open Classical in
def join (x y : Tile G) : Stage G :=
  if h : ∃ z, Vt x y z then cell h.choose else failed

def mul : Stage G → Stage G → Stage G
  | blank, b => b
  | cell x, blank => cell x
  | cell x, cell y => join x y
  | _, _ => failed

theorem right (a : Stage G) : mul a blank = a := by cases a <;> rfl
theorem left (a : Stage G) : mul blank a = a := rfl
theorem zero (a : Stage G) : mul a failed = failed := by cases a <;> rfl

theorem down (p : Vt x y z) : mul (cell x) (cell y) = cell z := by
  have h := Exists.intro z p (p := fun t => Vt x y t)
  exact (dite_eq_left h).trans (congrArg cell (h.choose_spec.unique p))

theorem factor (e : mul (cell x) (cell y) = cell z) : Vt x y z := by
  change join x y = _ at e
  unfold join at e
  split at e
  · rename_i h
    cases e
    exact h.choose_spec
  contradiction

theorem join_cases (x y : Tile G) :
    mul (cell x) (cell y) = failed ∨ ∃ z, Vt x y z ∧ mul (cell x) (cell y) = cell z := by
  by_cases e : ∃ z, Vt x y z
  · exact .inr ⟨_,e.choose_spec,down e.choose_spec⟩
  exact .inl (dite_eq_right e)

theorem triple (x y z : Tile G) :
    mul (mul (cell x) (cell y)) (cell z) = mul (cell x) (mul (cell y) (cell z)) := by
  rcases join_cases x y with i|⟨a,p,i⟩
  · rw [i]
    rcases join_cases y z with j|⟨b,q,j⟩
    · rw [j,zero]; rfl
    rw [j]
    rcases join_cases x b with k|⟨c,r,_⟩
    · rw [k]; rfl
    obtain ⟨_,s,_⟩ := v_reverse q r
    rw [down s] at i
    contradiction
  rw [i]
  rcases join_cases y z with j|⟨b,q,j⟩
  · rw [j,zero]
    rcases join_cases a z with k|⟨c,r,_⟩
    · exact k
    obtain ⟨_,s,_⟩ := v_assoc p r
    rw [down s] at j
    contradiction
  rw [j]
  rcases join_cases a z with k|⟨c,r,k⟩
  · rw [k]
    rcases join_cases x b with m|⟨_,l,_⟩
    · exact m.symm
    rw [down (p.unassoc q l)] at k
    contradiction
  rw [k,down (p.assoc r q)]

theorem assoc (a b c : Stage G) : mul (mul a b) c = mul a (mul b c) := by
  cases a with
  | blank | failed => rfl
  | cell x =>
    cases b with
    | blank | failed => rfl
    | cell y =>
      cases c with
      | blank => exact right _
      | failed => exact zero _
      | cell z => exact triple x y z

def length : Stage G → Nat
  | cell x => area x
  | _ => 0

theorem lengths (e : mul a b = cell x) : area x = a.length + b.length := by
  cases a with
  | blank => cases e; exact (Nat.zero_add _).symm
  | failed => contradiction
  | cell y =>
    cases b with
    | blank => cases e; rfl
    | failed => contradiction
    | cell z => exact area_add _ _ _ (factor e)

end Stage

end
end WeakUnits.Cells.Plane
