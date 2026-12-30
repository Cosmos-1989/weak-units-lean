module
public import WeakUnits.HorizontalLemma

@[expose] public section

/-! # A direct address graph from the expression of a pure two-cell -/
namespace WeakUnits.Cells.Plane.Ports
open Wiring.Address
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {D : Widths U} {x y z : Tile G} {l m n : Forest}
    {P Q : Name → Name → Prop}

def clique (l m : Forest) (a b : Name) := (a ∈ l ∨ a ∈ m) ∧ (b ∈ l ∨ b ∈ m)

/-- At a box, give its output wires new addresses below the first
input. Every pair of incident wires, including a repeated wire, is an edge. -/
inductive Draw (D : Widths U) : Tile G → Forest → Forest → (Name → Name → Prop) → Prop
  | box {w} (g : G w) (l : Forest) (p : l.length = D.len (Tile.symbol g).src) :
    Draw D (Tile.symbol g) l (children (first l) (D.len (Tile.symbol g).tgt))
      (clique l (children (first l) (D.len (Tile.symbol g).tgt)))
  | across {x y z : Tile G} {l r m s P Q} : H x y z →
    Draw D x l m P → Draw D y r s Q →
    Draw D z (l ++ r) (m ++ s) (fun a b => P a b ∨ Q a b)
  | down {x y z : Tile G} {l m n P Q} : Vt x y z →
    Draw D x l m P → Draw D y m n Q → Draw D z l n (fun a b => P a b ∨ Q a b)

def Reachable (P : Name → Name → Prop) :=
  ∀ ⦃a b⦄, P a a → P b b → Nonempty (Obstruction.Route P a b)

theorem reveal {u : Tile (Tagged G)} (p : (decorate D G).run x l m u) :
    Draw D x l m (adjacent D u) := by
  revert l m u
  refine Tile.induction (F := fun x => ∀ {l m u}, (decorate D G).run x l m u →
    Draw D x l m (adjacent D u)) ?_ ?_ ?_ x
  · rintro w g l m u ⟨k,⟨e,rfl,rfl⟩,rfl⟩
    have h : adjacent D (Tile.symbol (G := Tagged G) (g,l)) =
        clique l (children (first l) (D.len (Tile.symbol g).tgt)) := by
      funext a b
      exact propext at_letter
    rw [h]
    exact .box g l e
  · intro x y z e i j l m u h
    rw [(decorate D G).tensor e] at h
    cases h with
    | @mk l r m s a b c h k f =>
      rw [show adjacent D u = (fun p q => adjacent D a p q ∨ adjacent D b p q) from
        funext fun _ => funext fun _ => propext (joined f)]
      exact .across e (i h) (j k)
  intro x y z e i j l m u h
  rw [(decorate D G).stack e] at h
  cases h with
  | @mk l m n a b c h k f =>
    rw [show adjacent D u = (fun p q => adjacent D a p q ∨ adjacent D b p q) from
      funext fun _ => funext fun _ => propext (joined f)]
    exact .down e (i h) (j k)

end WeakUnits.Cells.Plane.Ports
