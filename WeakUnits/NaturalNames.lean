module
public import WeakUnits.ArmBijection

@[expose] public section

/-! # Canonical wire addresses commute with every change of labels -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {D : Widths U}
    {G K : U.Ends → Type} {x y z u v w : Tile G}
    {α β γ δ : Sigma G} {i j k : Nat} {l m n : List (Sigma G)}
noncomputable section

namespace Rename
variable (f : ∀ w, G w → K w)

open Wiring Wiring.Address

abbrev tags (f : ∀ w, G w → K w) (w) (t : Tagged G w) : Tagged K w := (f w t.1,t.2)

theorem decorations {a : Tile (Tagged G)} {l m : Forest} (h : (decorate D G).run x l m a) :
    (decorate D K).run (act f x) l m (act (tags f) a) := by
  revert l m a
  refine Tile.induction (F := fun x => ∀ {l m a}, (decorate D G).run x l m a →
    (decorate D K).run (act f x) l m (act (tags f) a)) ?_ ?_ ?_ x
  · intro w g l m a t
    obtain ⟨k,⟨q,rfl,rfl⟩,rfl⟩ := t
    exact ⟨(f w g,l),⟨q,rfl,rfl⟩,rfl⟩
  · intro x y z p hx hy l m a t
    rw [(decorate D G).tensor p] at t
    rw [(decorate D K).tensor ((Subst.rename f).products p)]
    obtain ⟨u,v,k⟩ := t
    exact ⟨hx u,hy v,(Subst.rename (tags f)).products k⟩
  intro x y z p hx hy l m a t
  rw [(decorate D G).stack p] at t
  rw [(decorate D K).stack ((Subst.rename f).products p)]
  obtain ⟨u,v,k⟩ := t
  exact ⟨hx u,hy v,(Subst.rename (tags f)).products k⟩

theorem natural (D : Widths U) (x : Tile G) :
    act (tags f) (label D x) = label D (act f x) :=
  ((projection D K).toFunctional.deterministic (decorations f (assigned D x).choose_spec.choose_spec)
    (assigned D (act f x)).choose_spec.choose_spec rfl).2

end Rename

open Wiring Wiring.Address

/-- The cost for any word, including repetitions, is taken on its
incidence diagram with distinct occurrences. -/
def exterior (D : Widths U) (x : Tile G) : Nat := least D (label D x)

theorem natural (D : Widths U) (f : ∀ w, G w → K w) (x : Tile G) :
    exterior D (Rename.act f x) = exterior D x := by
  unfold exterior
  rw [← Rename.natural]
  apply Rename.cost_eq
  rw [Rename.natural]
  exact simple_named (distinct _ _)

theorem on_simple (D : Widths U) (s : Simple x) : exterior D x = least D x := by
  have k := Rename.cost_eq (G := Tagged G) (K := G) (x := label D x) (fun _ a => a.1) D
  change Simple ((erase G).act (label D x)) →
    least D ((erase G).act (label D x)) = least D (label D x) at k
  rw [forget] at k
  exact (k s).symm

end
end WeakUnits.Cells.Plane.Paths.Arms
