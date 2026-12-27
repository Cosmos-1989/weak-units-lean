module
public import WeakUnits.RealPadding

@[expose] public section

/-! # Composition of planar substitutions on all pure shapes -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel
variable {G K L : U.Ends → Type}
namespace Subst

def followed (f : Subst G K) (g : Subst K L) : Subst G L :=
  ⟨fun w a => extension (free U.next L) g.image w (f.image w a)⟩

def unchanged (G : U.Ends → Type) := rename (G := G) (fun _ a => a)

variable (f : Subst G K) (g : Subst K L)

theorem act_followed (x : Tile G) : (f.followed g).act x = g.act (f.act x) := by
  refine Tile.induction (F := fun x => (f.followed g).act x = g.act (f.act x))
    (fun _ => rfl) ?_ ?_ x
  all_goals
    intro x y z p a b
    have h := (f.followed g).products p
    rw [a,b] at h
    exact h.unique (g.products (f.products p))

theorem act_unchanged (x : Tile G) : (unchanged G).act x = x := by
  refine Tile.induction (F := fun x => (unchanged G).act x = x)
    (fun _ => rfl) ?_ ?_ x
  all_goals
    intro x y z p a b
    have h := (unchanged G).products p
    rw [a,b] at h
    exact h.unique p

theorem nerve_followed {X} (s : (pureNerve (two G)).obj X) :
    (f.followed g).nerve.app s = g.nerve.app (f.nerve.app s) := by
  cases X with
  | none => cases s
  | some X =>
    refine Native.String.ext (fun _ _ => rfl) ?_
    intro i
    apply heq_of_eq
    refine Native.String.ext (fun _ _ => rfl) ?_
    intro j
    exact (Piece.mk.inj (f.act_followed g (⟨_,(s.cell i).cell j⟩ : Tile G))).2

theorem nerve_unchanged {X} (s : (pureNerve (two G)).obj X) :
    (unchanged G).nerve.app s = s := by
  cases X with
  | none => cases s
  | some X =>
    refine Native.String.ext (fun _ _ => rfl) ?_
    intro i
    apply heq_of_eq
    refine Native.String.ext (fun _ _ => rfl) ?_
    intro j
    exact (Piece.mk.inj (act_unchanged (⟨_,(s.cell i).cell j⟩ : Tile G))).2

theorem nerve_rename (p : ∀ w, G w → K w) (q : ∀ w, K w → L w)
    {X} (s : (pureNerve (two G)).obj X) :
    (rename (fun w t => q w (p w t))).nerve.app s =
      (rename q).nerve.app ((rename p).nerve.app s) :=
  nerve_followed (rename p) (rename q) s

end Subst

end
end WeakUnits.Cells.Plane
