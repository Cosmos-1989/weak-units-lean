module
public import WeakUnits.Locks

@[expose] public section

/-! # Lists of nonidentity arrows as subdivisions of histories -/
namespace WeakUnits.Words
open Factorizations
variable {G C : Type}

/-- The path facts needed at either dimension. A nonempty history fixes
its two endpoints, even when the ambient category has many objects. -/
structure Model (G C : Type) where
  presents : C → List G → Prop
  rule : G → G → G → G → Prop
  unique : ∀ {l a b}, l ≠ [] → presents a l → presents b l → a = b
  split : ∀ {l k a}, presents a (l ++ k) → ∃ b c, presents b l ∧ presents c k
  changes : ∀ {a l k i}, presents a l → Adjacent rule i l k → presents a k
  same : ∀ {a l k}, presents a l → presents a k → Locked rule [] l k

variable {M : Model G C} {l k m : List G} {p q : List C} {a b : C} {K L : List Nat}

inductive Blocks (M : Model G C) : List G → List Nat → List C → Prop
  | one {l : List G} {a : C} (pos : l ≠ []) (h : M.presents a l) : Blocks M l [] [a]
  | more {l k : List G} {K : List Nat} {a : C} {p : List C}
      (pos : l ≠ []) (h : M.presents a l) (rest : Blocks M k K p) :
      Blocks M (l ++ k) (shift l.length K) (a::p)

/-- An actual list of positive factors whose composite is a. -/
def Factors (M : Model G C) (a : C) (p : List C) :=
  ∃ l K, M.presents a l ∧ Blocks M l K p

namespace Blocks

theorem nonempty (h : Blocks M l K p) : l ≠ [] ∧ p ≠ [] := by
  cases h with
  | one g _ => exact ⟨g,by simp⟩
  | more g _ _ => exact ⟨fun e => g (List.append_eq_nil_iff.mp e).1,by simp⟩

theorem positions (h : Blocks M l K p) : Positions l.length K := by
  induction h with
  | one => simp [Positions]
  | @more l k K a p g _ u ih =>
    have n := List.length_pos_iff.mpr g
    have m := List.length_pos_iff.mpr u.nonempty.1
    rw [List.length_append]
    constructor
    · rw [shift,List.pairwise_cons,List.pairwise_map]
      constructor
      · intro x e
        obtain ⟨i,t,rfl⟩ := List.mem_map.mp e
        have := ih.2 i t
        omega
      · exact ih.1.imp (fun {_ _} e => Nat.add_lt_add_left e _)
    intro x e
    rcases List.mem_cons.mp e with rfl|e
    · omega
    obtain ⟨i,t,rfl⟩ := List.mem_map.mp e
    have := ih.2 i t
    omega

theorem exists_list (h : M.presents a l) (pos : l ≠ []) (t : Positions l.length K) :
    ∃ p, Blocks M l K p := by
  generalize hz : K.length = n
  induction n using Nat.strongRecOn generalizing K a l with
  | ind n ih =>
    cases K with
    | nil => exact ⟨_,.one pos h⟩
    | cons i K =>
      obtain ⟨gt,lt⟩ := t.2 i List.mem_cons_self
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp t.1
      let p := l.take i
      let q := l.drop i
      have e : l = p ++ q := (List.take_append_drop _ _).symm
      have len : p.length = i := by simp [p,Nat.min_eq_left (Nat.le_of_lt lt)]
      have rem : q.length = l.length - i := List.length_drop
      let J := K.map (· - i)
      have v : Positions q.length J := by
        constructor
        · apply List.pairwise_map.mpr
          rw [List.pairwise_iff_getElem] at tail ⊢
          intro r s hr hs rs
          have g := tail r s hr hs rs
          have m := head _ (List.getElem_mem (l := K) hr)
          omega
        intro j m
        obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
        have y := t.2 j (List.mem_cons_of_mem _ mj)
        have w := head j mj
        omega
      have r : shift p.length J = i::K := by
        rw [shift,len]
        unfold J
        rw [List.map_map]
        exact congrArg (List.cons i) ((List.map_congr_left (g := id)
          (fun a m => Nat.add_sub_of_le (Nat.le_of_lt (head a m)))).trans (List.map_id _))
      obtain ⟨b,c,f,g⟩ := M.split (l := p) (k := q) (e ▸ h)
      obtain ⟨u,w⟩ := ih J.length (by simp [J] at hz ⊢; omega) g (List.length_pos_iff.mp (by omega)) v rfl
      rw [e,← r]
      exact ⟨_,.more (List.length_pos_iff.mp (by omega)) f w⟩

theorem unique (h : Blocks M l K p) (g : Blocks M l K q) : p = q := by
  induction h generalizing q with
  | one pos a =>
    cases g with
    | one _ b => exact congrArg (fun x => [x]) (M.unique pos a b)
  | @more l k K a p pos f u ih =>
    generalize e : l ++ k = x at g
    generalize t : shift l.length K = y at g
    cases g with
    | one => cases t
    | more _ b r =>
      obtain ⟨len,sh⟩ := List.cons.inj t
      obtain ⟨rfl,rfl⟩ := List.append_inj e len
      have eq := (List.map_inj_right (f := (l.length + ·)) (fun _ _ => Nat.add_left_cancel)).mp sh
      subst_vars
      rw [M.unique pos f b,ih r]

end Blocks
end WeakUnits.Words
