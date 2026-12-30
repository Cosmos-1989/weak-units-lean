module
public import WeakUnits.CellCoordinates
public import WeakUnits.NativeLayers

@[expose] public section

/-! # Positive wreath diagrams of arbitrary nonunital strict categories -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

variable {N : System A.next W} {M : System A'.next W} {h : d < directions}

/-- Point labels and one diagram in the prescribed hom for each column.
No empty composite is specified. -/
structure String (N : System A.next W) (a : B) (X : Shape J) where
  node : ∀ k, k ≤ X.len → A.X a
  cell : ∀ j : Fin X.len, (N.atShape (X.slot j)).X
    (bd (node j.val (Nat.le_of_lt j.isLt)) (node (j.val+1) j.isLt))

namespace String

theorem ext {r s : String N a X} (p : ∀ k hk, r.node k hk = s.node k hk)
    (q : ∀ j, HEq (r.cell j) (s.cell j)) : r = s := by
  have u := funext fun k => funext (p k)
  cases r
  cases s
  dsimp only at u q
  cases u
  cases funext fun j => eq_of_heq (q j)
  rfl

def mul (p : S.P i a b c) (r : String N a X) (s : String N b X) : String N c X where
  node k hk := A.op p (r.node k hk) (s.node k hk)
  cell j := (N.atShape _).op (low p _ _ _ _) (r.cell j) (s.cell j)

def layer (N : System A.next W) (X : Shape J) : Layer S where
  X a := String N a X
  op := mul
  laws := by
    constructor
    · intro i a b c l g r p q u v x y z
      apply ext (fun k hk => A.laws.1 p q u v (x.node k hk) (y.node k hk) (z.node k hk))
      exact fun j => assoc_heq (N.atShape (X.slot j)) (low p _ _ _ _) (low q _ _ _ _)
        (low u _ _ _ _) (low v _ _ _ _) (x.cell j) (y.cell j) (z.cell j)
    · intro i j a b c d e f g h k ij ab cd ef ac bd gh x y z w
      apply ext (fun k hk => A.laws.2 ij ab cd ef ac bd gh
        (x.node k hk) (y.node k hk) (z.node k hk) (w.node k hk))
      exact fun v => rect_heq (N.atShape (X.slot v)) ij (low ab _ _ _ _) (low cd _ _ _ _)
        (low ef _ _ _ _) (low ac _ _ _ _) (low bd _ _ _ _) (low gh _ _ _ _)
        (x.cell v) (y.cell v) (z.cell v) (w.cell v)

/-! ## Restriction along a positive map
In each output column the selected input interval is nonempty.
Read its columns from left to right, using only the given strict products. -/
variable {l m u : Nat}

def Pick (W : Wide J) (X : Shape J) (x : J.Obj) (l u : Nat) :=
  ∀ k : Fin X.len, l ≤ k.val → k.val < u → {p : J.hom x (X.slot k) // W.has p}

def Pick.clip (e : Pick W X x l u) {l' u' : Nat} (p : l ≤ l') (q : u' ≤ u) :
    Pick W X x l' u' :=
  fun k a b => e k (Nat.le_trans p a) (Nat.lt_of_lt_of_le b q)

variable (r : String N a X) (h : d < directions)

def entry (k : Fin X.len) (f : {p : J.hom x (X.slot k) // W.has p}) :=
  (N.pull f.val f.property).val _ (r.cell k)

def read (l : Nat) : ∀ (u : Nat) (v : l < u) (w : u ≤ X.len), Pick W X x l u →
    (N.atShape x).X (bd (r.node l (Nat.le_trans (Nat.le_of_lt v) w)) (r.node u w))
  | 0,v,_,_ => (Nat.not_lt_zero _ v).elim
  | u+1,v,w,e =>
    if t : l < u then
      (N.atShape x).op (high h _ _ _)
        (read l u t (Nat.le_of_lt w) (e.clip (Nat.le_refl _) (Nat.le_succ _)))
        (r.entry ⟨u,w⟩ (e _ (Nat.le_of_lt t) (Nat.lt_succ_self _)))
    else by
      have z := Nat.le_antisymm (Nat.le_of_lt_succ v) (Nat.le_of_not_gt t)
      subst u
      exact r.entry ⟨l,w⟩ (e _ (Nat.le_refl _) (Nat.lt_succ_self _))

def picked (g : Theta.Hom X Y) (p : W.step.has g) (j : Fin X.len) :
    Pick W Y (X.slot j) (g.outer.atV j.val (Nat.le_of_lt j.isLt))
      (g.outer.atV (j.val+1) j.isLt) :=
  fun k e u => ⟨g.inner j k ⟨e,u⟩,p.2 _ _ _⟩

variable (h : d < directions)
def along (g : Theta.Hom X Y) (p : W.step.has g) (r : String N a Y) : String N a X where
  node k hk := r.node _ (g.outer.bound k hk)
  cell j := r.read h _ _ (p.1.step j) (g.outer.bound _ j.isLt) (picked g p j)

end String

end Native
end
end WeakUnits.Cells
