module
public import WeakUnits.WireWidths
public import WeakUnits.Orders

@[expose] public section

/-!
# Drawing positive histories

Inputs and outputs tile the same interval of gaps. A drawing relates
an ordinary history to a schedule of named boxes and the successive
frontiers of labelled wires. Each placement is forced by the frontier
and the left endpoint of the next box.
-/
namespace WeakUnits.Rewriting
open Line
variable {P : Rules}

structure Tile (P : Rules) where
  left : Nat
  rule : P.Box
  lower : Line P.Edge
  upper : Line P.Edge
  src : read lower = P.input rule
  dst : read upper = P.output rule
  balance : mass lower = mass upper

namespace Tile

def right (a : Tile P) := a.left + mass a.lower
def covers (a : Tile P) (i : Nat) : Prop := a.left ≤ i ∧ i < a.right
def meets (a b : Tile P) : Prop := ∃ i, a.covers i ∧ b.covers i

theorem pos (a : Tile P) : a.left < a.right := by
  have h : a.lower ≠ [] := fun e => P.positive _ (a.src.symm.trans (read_empty.mpr e))
  exact Nat.lt_add_of_pos_right (Line.pos h)

theorem meets_iff (a b : Tile P) : a.meets b ↔ a.left < b.right ∧ b.left < a.right := by
  have u := a.pos
  have v := b.pos
  constructor
  · rintro ⟨i,⟨_,_⟩,_,_⟩
    omega
  · intro h
    exact ⟨max a.left b.left,by unfold covers; omega,by unfold covers; omega⟩

theorem apart (a b : Tile P) : ¬ a.meets b ↔ a.right ≤ b.left ∨ b.right ≤ a.left := by
  rw [meets_iff]
  omega

theorem self (a : Tile P) : a.meets a := (a.meets_iff a).mpr ⟨a.pos,a.pos⟩

theorem symm {a b : Tile P} : a.meets b → b.meets a :=
  fun ⟨i,h,k⟩ => ⟨i,k,h⟩
end Tile

/-- Live wires below and above an individual step. -/
inductive Draw (a : Tile P) : Line P.Edge → Step P → Line P.Edge → Prop where
  | place (l r : Line P.Edge) (pos : mass l = a.left) :
      Draw a (l ++ a.lower ++ r) ⟨read l,a.rule,read r⟩ (l ++ a.upper ++ r)

variable {E : Type} {d : E → Tile P} {p q : List E} {l k : History P}
    {x y z : Line P.Edge} {s t : Step P} {a b : Tile P}

namespace Draw
theorem src (h : Draw a x s y) : read x = s.src := by
  cases h
  simp [Step.src,a.src]

theorem dst (h : Draw a x s y) : read y = s.dst := by
  cases h
  simp [Step.dst,a.dst]

theorem mass_eq (h : Draw a x s y) : mass x = mass y := by
  cases h
  simp [a.balance]

theorem inside (h : Draw a x s y) : a.right ≤ mass x := by
  cases h with
  | place l r u => simp [Tile.right,u]

theorem det (h : Draw a x s y) (g : Draw a x t z) : s = t ∧ y = z := by
  cases h with
  | place u v e =>
    have spec {x' : Line P.Edge} (r : Draw a x' t z) (eq : u ++ a.lower ++ v = x') :
        (⟨read u,a.rule,read v⟩ : Step P) = t ∧ u ++ a.upper ++ v = z := by
      cases r with
      | place u' v' e' =>
        rw [List.append_assoc,List.append_assoc] at eq
        obtain ⟨rfl,h⟩ := split_eq eq (e.trans e'.symm)
        obtain rfl := List.append_cancel_left h
        exact ⟨rfl,rfl⟩
    exact spec g rfl

theorem same_left (h : Draw a x s y) (g : Draw b x s z) : a.left = b.left := by
  cases h with
  | place u v e =>
    have spec {x' : Line P.Edge} {t : Step P} (r : Draw b x' t z)
        (eq : u ++ a.lower ++ v = x') (p : (⟨read u,a.rule,read v⟩ : Step P) = t) :
        a.left = b.left := by
      cases r with
      | place u' v' e' =>
        rw [List.append_assoc,List.append_assoc] at eq
        obtain ⟨rfl,_⟩ := split_read eq (congrArg Step.left p)
        exact e.symm.trans e'
    exact spec g rfl rfl

end Draw

inductive Plot (d : E → Tile P) : Line P.Edge → List E → History P → Line P.Edge → Prop where
  | nil (x : Line P.Edge) : Plot d x [] [] x
  | cons {x y z : Line P.Edge} {i : E} {s : Step P} {l : History P} {p : List E} :
      Draw (d i) x s y → Plot d y p l z → Plot d x (i::p) (s::l) z

namespace Plot

theorem length (h : Plot d x p l y) : p.length = l.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem mass_eq (h : Plot d x p l y) : mass x = mass y := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact a.mass_eq.trans ih

theorem run (h : Plot d x p l y) : Run (read x) l (read y) := by
  induction h with
  | nil => exact .nil _
  | cons a _ ih => exact .cons a.src (a.dst ▸ ih)

theorem det (h : Plot d x p l y) (g : Plot d x p k z) : l = k ∧ y = z := by
  induction h generalizing k z with
  | nil => cases g; exact ⟨rfl,rfl⟩
  | cons a _ ih =>
    cases g with
    | cons b h =>
      obtain ⟨rfl,rfl⟩ := a.det b
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩

theorem append (h : Plot d x p l y) (g : Plot d y q k z) : Plot d x (p ++ q) (l ++ k) z := by
  induction h with
  | nil => exact g
  | cons a _ ih => exact .cons a (ih g)

theorem split (h : Plot d x (p ++ q) l z) :
    ∃ y m k, l = m ++ k ∧ Plot d x p m y ∧ Plot d y q k z := by
  induction p generalizing x l with
  | nil => exact ⟨x,[],l,rfl,.nil _,h⟩
  | cons i p ih =>
    cases h with
    | @cons _ _ _ _ s _ _ a t =>
      obtain ⟨y,m,k,rfl,b,c⟩ := ih t
      exact ⟨y,s::m,k,rfl,.cons a b,c⟩

theorem split_steps (h : Plot d x p (l ++ k) z) :
    ∃ y u v, p = u ++ v ∧ Plot d x u l y ∧ Plot d y v k z := by
  induction l generalizing x p with
  | nil => exact ⟨x,[],p,rfl,.nil _,h⟩
  | cons s l ih =>
    cases h with
    | @cons _ _ _ i _ _ _ a t =>
      obtain ⟨y,u,v,rfl,b,c⟩ := ih t
      exact ⟨y,i::u,v,rfl,.cons a b,c⟩

theorem rename {F : Type} (f : F → E) {w : List F} (h : Plot d x (w.map f) l y) :
    Plot (d ∘ f) x w l y := by
  induction w generalizing x l with
  | nil => cases h; exact .nil _
  | cons i w ih =>
    cases h with
    | cons a t => exact .cons a (ih t)

theorem inside (h : Plot d x p l y) {i} (e : i ∈ p) : (d i).right ≤ mass x := by
  induction h with
  | nil => contradiction
  | cons a _ ih =>
    rcases List.mem_cons.mp e with rfl|e
    · exact a.inside
    rw [a.mass_eq]
    exact ih e

end Plot
end WeakUnits.Rewriting
