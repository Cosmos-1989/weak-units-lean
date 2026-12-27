module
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
abbrev bd (u v : A.X a) : A.Ends := ⟨a,u,v⟩

abbrev low (p : S.P i a b c) (r s : A.X a) (t u : A.X b) :
    A.next.P i (bd r s) (bd t u) (bd (A.op p r t) (A.op p s u)) :=
  Layer.Join.low p r s t u

abbrev high (h : d < directions) (p q r : A.X a) :
    A.next.P ⟨d,h⟩ (bd p q) (bd q r) (bd p r) :=
  Layer.Join.top (A := A) (i := ⟨d,h⟩) rfl p q r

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

end String

end Native
end
end WeakUnits.Cells
