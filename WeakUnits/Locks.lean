module
public import WeakUnits.Factorizations

@[expose] public section

/-!
# Exchanges that respect cuts

Positions are counted from one. An exchange across position i changes
letters i and i+1. Locks are positions at which a factor ends.
-/
namespace WeakUnits.Words
variable {G : Type} {R : G → G → G → G → Prop}
  {l k m p q : List G} {i j : Nat} {K L : List Nat}

inductive Adjacent (R : G → G → G → G → Prop) : Nat → List G → List G → Prop
  | swap (p q : List G) {a b c d : G} (r : R a b c d) :
      Adjacent R (p.length+1) (p ++ a::b::q) (p ++ c::d::q)

inductive Locked (R : G → G → G → G → Prop) (K : List Nat) : List G → List G → Prop
  | refl (l : List G) : Locked R K l l
  | one {l k : List G} {i : Nat} : Adjacent R i l k → i ∉ K → Locked R K l k
  | trans {l k m : List G} : Locked R K l k → Locked R K k m → Locked R K l m

def shift (n : Nat) (K : List Nat) := n :: K.map (n + ·)

theorem split_eq (le : p.length ≤ l.length) (h : p ++ q = l ++ k) :
    ∃ v, l = p ++ v ∧ q = v ++ k := by
  obtain ⟨v,rfl⟩ := List.prefix_of_prefix_length_le ⟨q,h⟩ ⟨k,rfl⟩ le
  exact ⟨v,rfl,List.append_cancel_left (h.trans (List.append_assoc _ _ _))⟩

namespace Adjacent

theorem length (h : Adjacent R i l k) : l.length = k.length := by cases h; simp

theorem bounds (h : Adjacent R i l k) : 0 < i ∧ i < l.length := by cases h; simp

theorem suffix (h : Adjacent R i l k) (m : List G) : Adjacent R i (l ++ m) (k ++ m) := by
  cases h with
  | swap p q g => simpa using swap p (q ++ m) g

theorem after (p : List G) (h : Adjacent R i l k) :
    Adjacent R (p.length+i) (p ++ l) (p ++ k) := by
  cases h with
  | swap u v g => simpa [Nat.add_assoc] using swap (p ++ u) v g

theorem left (h : Adjacent R i (l ++ k) m) (lt : i < l.length) :
    ∃ u, Adjacent R i l u ∧ m = u ++ k := by
  obtain ⟨p,q,a,b,c,d,t,r,e,f⟩ :
      ∃ p q a b c d, R a b c d ∧ i = List.length p + 1 ∧ l ++ k = p ++ a::b::q ∧
        m = p ++ c::d::q := by
    generalize z : l ++ k = x at h
    cases h with
    | swap p q g => exact ⟨p,q,_,_,_,_,g,rfl,rfl,rfl⟩
  subst i m
  have le : (p ++ [a,b]).length ≤ l.length := by simp; omega
  rw [show p ++ a::b::q = (p ++ [a,b]) ++ q by simp] at e
  obtain ⟨v,eq,rfl⟩ := split_eq le e.symm
  rw [eq]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  exact ⟨_,.swap p v t,by simp⟩

theorem right (h : Adjacent R i (l ++ k) m) (lt : l.length < i) :
    ∃ j u, i = l.length+j ∧ Adjacent R j k u ∧ m = l ++ u := by
  generalize z : l ++ k = x at h
  cases h with
  | swap p q g =>
    have le : l.length ≤ p.length := by omega
    obtain ⟨v,rfl,rfl⟩ := split_eq le z
    exact ⟨_,_,by simp [Nat.add_assoc],.swap v q g,by simp⟩

end Adjacent

namespace Locked

theorem length (h : Locked R K l k) : l.length = k.length := by
  induction h with
  | refl => rfl
  | one g _ => exact g.length
  | trans _ _ ih jh => exact ih.trans jh

theorem left (h : Locked R [] l k) (m : List G) (K : List Nat) :
    Locked R (shift l.length K) (l ++ m) (k ++ m) := by
  induction h with
  | refl => exact .refl _
  | trans a _ ih jh => exact ih.trans (a.length.symm ▸ jh)
  | one g _ =>
    refine .one (g.suffix m) ?_
    have t := g.bounds.2
    intro e
    rcases List.mem_cons.mp e with e|e
    · omega
    obtain ⟨_,_,f⟩ := List.mem_map.mp e
    omega

theorem right (p : List G) (h : Locked R K l k) :
    Locked R (shift p.length K) (p ++ l) (p ++ k) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih jh => exact ih.trans jh
  | one g f =>
    refine .one (g.after p) ?_
    have t := g.bounds.1
    intro e
    rcases List.mem_cons.mp e with e|e
    · omega
    obtain ⟨_,m,q⟩ := List.mem_map.mp e
    exact f (Nat.add_left_cancel q ▸ m)

end Locked
end WeakUnits.Words
