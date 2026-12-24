module
public import WeakUnits.WireAddresses

@[expose] public section

/-! # Canonical names for boxes from the ordered names of their input wires -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {C : Type} {G K L : U.Ends → Type} {D : Widths U}
    {x y z t u v : Tile G} {a b c r s : Tile K} {i₀ i₁ o₀ o₁ h k : List C}

namespace Wiring

namespace Address
variable {l m n r s : Forest} {α : Name} {D : Widths U}

abbrev Tagged (G : U.Ends → Type) (w : U.Ends) := G w × Forest

def erase (G : U.Ends → Type) : Subst (Tagged G) G := Subst.rename (fun _ t => t.1)

def first (l : Forest) : Name := l.headD []

def decorate (D : Widths U) (G : U.Ends → Type) : Gate D Name G (Tagged G) where
  gate g l m k := l.length = D.len (Tile.symbol g).src ∧
    m = children (first l) (D.len (Tile.symbol g).tgt) ∧ k = (g,l)
  legal := fun ⟨a,b,_⟩ => ⟨a,b.symm ▸ size _ _⟩

theorem projection (D : Widths U) (G : U.Ends → Type) :
    Gate.Projection (decorate D G) (erase G) where
  exists_gate _ _ h := ⟨_,_,h,rfl,rfl⟩
  unique := by
    rintro _ _ _ _ _ _ _ ⟨_,rfl,rfl⟩ ⟨_,rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  erases := by rintro _ _ _ _ _ ⟨_,_,rfl⟩; rfl

def roots (D : Widths U) (x : Tile G) : Forest := children [] (D.len x.src)

theorem assigned (D : Widths U) (x : Tile G) :
    ∃ m a, (decorate D G).run x (roots D x) m a :=
  (projection D G).toFunctional.total x (size _ _)

def label (D : Widths U) (x : Tile G) : Tile (Tagged G) := (assigned D x).choose_spec.choose

theorem forget (D : Widths U) (x : Tile G) : (erase G).act (label D x) = x :=
  (projection D G).project (assigned D x).choose_spec.choose_spec

theorem visible (D : Widths U) (x : Tile G) : (decorate D G).Visible (label D x) :=
  ⟨_,_,_,(assigned D x).choose_spec.choose_spec⟩

def times (G : U.Ends → Type) (a : Name) : Weight (Tagged G) where
  onGen t := if first t.2 = a then 1 else 0

variable {u₀ u₁ u₂ : Tile (Tagged G)}

def Distinct (u : Tile (Tagged G)) := ∀ α, (times G α).count u ≤ 1

end Address

end Wiring

end
end WeakUnits.Cells.Plane
