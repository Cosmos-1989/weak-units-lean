module
public import WeakUnits.FreeArity
public import WeakUnits.Obstruction

@[expose] public section

/-! # The graph of typed roots and elementary changes -/
namespace WeakUnits.Cells.Native.RootGraph
open Obstruction
variable {B : Type} {d : Nat} {S : Signature B d} {A : Layer S} {G : B → Type}

/-- A binary root with its actual two factors, which are already cells. -/
structure Cut (A : Layer S) where
  axis : Fin 4
  l : B
  r : B
  out : B
  side : S.P axis l r out
  left : A.X l
  right : A.X r

def root {i a b c} (p : S.P i a b c) (x : A.X a) (y : A.X b) : Cut A :=
  ⟨i,a,b,c,p,x,y⟩

def Cut.total (v : Cut A) : Sigma A.X := ⟨v.out,A.op v.side v.left v.right⟩

/-- The two binary coarsenings of a three-term string or a matching square.
The lower-dimensional boundary is part of each of the six products. -/
inductive Move : Cut A → Cut A → Prop
  | string {i a b c e f g} (p : S.P i a b e) (q : S.P i e c g)
      (r : S.P i b c f) (s : S.P i a f g) (x : A.X a) (y : A.X b) (z : A.X c) :
    Move (root q (A.op p x y) z) (root s x (A.op r y z))
  | grid {i j a b c e f g h k l} (ij : i < j)
      (p : S.P j a b f) (q : S.P j c e g) (r : S.P i f g l)
      (s : S.P i a c h) (t : S.P i b e k) (u : S.P j h k l)
      (x : A.X a) (y : A.X b) (z : A.X c) (w : A.X e) :
    Move (root r (A.op p x y) (A.op q z w)) (root u (A.op s x z) (A.op t y w))

theorem Move.same {v w : Cut A} (h : Move v w) : v.total = w.total := by
  cases h with
  | string p q r s x y z =>
    exact congrArg (Sigma.mk _) (A.laws.1 p q r s x y z)
  | grid e p q r s t u x y z w =>
    exact congrArg (Sigma.mk _) (A.laws.2 e p q r s t u x y z w)

theorem unchanged {v w : Cut A} (h : Route Move v w) : v.total = w.total := by
  induction h with
  | start => rfl
  | next _ e ih => exact ih.trans e.same
  | prev _ e ih => exact ih.trans e.same.symm

/-- The component of a cut is a well-defined property of a free term. -/
def seen (v : Cut A) : Root A where
  test p x y := Nonempty (Route Move v (root p x y))
  assoc p q r s x y z := by
    have m := Move.string (A := A) p q r s x y z
    exact ⟨fun ⟨h⟩ => ⟨.next h m⟩,fun ⟨h⟩ => ⟨.prev h m⟩⟩
  exchange e p q r s t u x y z w := by
    have m := Move.grid (A := A) e p q r s t u x y z w
    exact ⟨fun ⟨h⟩ => ⟨.next h m⟩,fun ⟨h⟩ => ⟨.prev h m⟩⟩

end WeakUnits.Cells.Native.RootGraph
