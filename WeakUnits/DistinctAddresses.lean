module
public import WeakUnits.AddressSeparation

@[expose] public section

/-! # All occurrences of a decorated word have distinct names even when labels repeat -/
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

variable {u₀ u₁ u₂ : Tile (Tagged G)}

theorem clean (h : (decorate D G).run x l m u₀) (e : Separate l) : Fresh l m u₀ := by
  revert l m u₀
  refine Tile.induction (F := fun x => ∀ {l m u₀}, (decorate D G).run x l m u₀ →
    Separate l → Fresh l m u₀) ?_ ?_ ?_ x
  · intro w g l m u h _
    obtain ⟨k,⟨t,rfl,rfl⟩,rfl⟩ := h
    cases l with
    | nil => exact ((Nat.ne_of_gt (D.pos (Tile.symbol g).src)) t.symm).elim
    | cons a l => exact Fresh.single g a l _
  · intro x y z p l r _ _ _ h e
    rw [(decorate D G).tensor p] at h
    obtain ⟨i,j,q⟩ := h
    obtain ⟨a,b,_⟩ := List.pairwise_append.mp e
    exact Fresh.across q e (l i a) (r j b)
  intro x y z p l r _ _ _ h e
  rw [(decorate D G).stack p] at h
  obtain ⟨i,j,q⟩ := h
  have v := l i e
  exact Fresh.down q v (r j v.clean)

theorem distinct (D : Widths U) (x : Tile G) : Distinct (label D x) :=
  (clean (assigned D x).choose_spec.choose_spec (apart [] _)).once

theorem weights (W : Weight G) (x : Tile (Tagged G)) :
    W.count ((erase G).act x) = (Weight.mk (G := Tagged G) (fun t => W.onGen t.1)).count x := by
  let M : Weight (Tagged G) := ⟨fun t => W.onGen t.1⟩
  refine Tile.induction (F := fun x => W.count ((erase G).act x) = M.count x) (fun _ => rfl)
    ?_ ?_ x
  all_goals
    intro a b c k h l
    rw [W.add ((erase G).products k),M.add k,h,l]

theorem area_erase (x : Tile (Tagged G)) : Band.area ((erase G).act x) = Band.area x :=
  (Weight.total _).symm.trans ((weights (Weight.all G) x).trans (Weight.total _))

theorem branches_erase (D : Widths U) (x : Tile (Tagged G)) :
    number D ((erase G).act x) = number D x := weights (branches D G) x

end Address

end Wiring

end
end WeakUnits.Cells.Plane
