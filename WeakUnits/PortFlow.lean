module
public import WeakUnits.ColourBoundary

@[expose] public section

/-! # Wire lists seen by any subexpression of a decorated cell -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ports
open Wiring.Address
variable {G : U.Ends → Type} {l r m s n : Forest} {i j k : Nat}
    {α β γ : Name} {x y z : Tile G} {u v w : Tile (Tagged G)} {D : Widths U}
    {χ : Name → Prop}

def Flow (D : Widths U) (u : Tile (Tagged G)) (l m : Forest) :=
  ∃ x, (decorate D G).flip.run u l m x

namespace Flow

theorem top (D : Widths U) (x : Tile G) : ∃ m, Flow D (label D x) (roots D x) m :=
  ⟨_,x,(decorate D G).swap (assigned D x).choose_spec.choose_spec⟩

theorem widths (h : Flow D u l m) : l.length = D.len u.src ∧ m.length = D.len u.tgt := by
  obtain ⟨_,p⟩ := h
  exact ((decorate D G).flip.rigid u).sizes p

theorem pos (h : Flow D u l m) : 0 < l.length ∧ 0 < m.length :=
  ⟨Nat.lt_of_lt_of_eq (D.pos _) h.widths.1.symm,Nat.lt_of_lt_of_eq (D.pos _) h.widths.2.symm⟩

theorem atom {w} {a : Tagged G w} (h : Flow D (Tile.symbol a) l m) :
    l = a.2 ∧ m = children (first l) (D.len (Tile.symbol a).tgt) := by
  obtain ⟨_,_,⟨_,e,p⟩,_⟩ := h
  exact ⟨(congrArg Prod.snd p).symm,e⟩

theorem tensor (h : Flow D w l m) (p : H u v w) :
    ∃ l₁ l₂ m₁ m₂, l = l₁ ++ l₂ ∧ m = m₁ ++ m₂ ∧ Flow D u l₁ m₁ ∧ Flow D v l₂ m₂ := by
  obtain ⟨_,e⟩ := h
  rw [(decorate D G).flip.tensor p] at e
  obtain ⟨a,b,_⟩ := e
  exact ⟨_,_,_,_,rfl,rfl,⟨_,a⟩,⟨_,b⟩⟩

theorem stack (h : Flow D w l m) (p : Vt u v w) : ∃ n, Flow D u l n ∧ Flow D v n m := by
  obtain ⟨_,e⟩ := h
  rw [(decorate D G).flip.stack p] at e
  obtain ⟨a,b,_⟩ := e
  exact ⟨_,⟨_,a⟩,⟨_,b⟩⟩

theorem induction {F : Tile (Tagged G) → Forest → Forest → Prop}
    (atom : ∀ {w} (a : Tagged G w) {l m}, Flow D (Tile.symbol a) l m → F (Tile.symbol a) l m)
    (tensor : ∀ {u v w l m r s}, H u v w → Flow D u l r → Flow D v m s →
      F u l r → F v m s → F w (l ++ m) (r ++ s))
    (stack : ∀ {u v w l m n}, Vt u v w → Flow D u l m → Flow D v m n →
      F u l m → F v m n → F w l n)
    (h : Flow D u l m) : F u l m := by
  revert l m
  refine Tile.induction (F := fun u => ∀ {l m}, Flow D u l m → F u l m) atom ?_ ?_ u
  · intro u v w p l r a b h
    obtain ⟨_,_,_,_,rfl,rfl,e,f⟩ := h.tensor p
    exact tensor p e f (l e) (r f)
  intro u v w p l r a b h
  obtain ⟨_,e,f⟩ := h.stack p
  exact stack p e f (l e) (r f)

end Flow

end Ports

end
end WeakUnits.Cells.Plane
