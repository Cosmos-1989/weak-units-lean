module
public import WeakUnits.PortNaming

@[expose] public section

/-! # A name used by an operation never recurs downstream or in an adjacent band -/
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

structure Fresh (l m : Forest) (u : Tile (Tagged G)) : Prop where
  clean : Separate m
  refines : Refines l m
  once : Distinct u
  input : ∀ α, 0 < (times G α).count u → Below l α
  output : ∀ α, 0 < (times G α).count u → ¬ Below m α

namespace Fresh

theorem single {w} (g : G w) (a : Name) (l : Forest) (n : Nat) :
    Fresh (a :: l) (children a n) (Tile.symbol (G := Tagged G) (g,a :: l)) := by
  have eq (b : Name) : (times G b).count (Tile.symbol (G := Tagged G) (g,a :: l)) =
      if a = b then 1 else 0 := rfl
  refine ⟨apart _ _,generated _ _ _,?_,?_,?_⟩
  · intro b
    rw [eq]
    split <;> decide
  · intro b h
    rw [eq] at h
    split at h
    · subst b
      exact ⟨a,.head _,⟨[],List.append_nil _⟩⟩
    omega
  intro b h
  rw [eq] at h
  split at h
  · subst b; exact consumed a n
  omega

theorem down (p : Vt u₀ u₁ u₂) (a : Fresh l m u₀) (b : Fresh m n u₁) :
    Fresh l n u₂ := by
  refine ⟨b.clean,a.refines.seq b.refines,?_,?_,?_⟩
  · intro α
    rw [(times G α).add p]
    have := a.once α
    have := b.once α
    by_cases k : 0 < (times G α).count u₀
    · by_cases j : 0 < (times G α).count u₁
      · exact (a.output α k (b.input α j)).elim
      omega
    omega
  · intro α h
    rw [(times G α).add p] at h
    by_cases k : 0 < (times G α).count u₀
    · exact a.input α k
    exact a.refines.down (b.input α (by omega))
  intro α h v
  rw [(times G α).add p] at h
  by_cases k : 0 < (times G α).count u₀
  · exact a.output α k (b.refines.down v)
  exact b.output α (by omega) v

theorem across (p : H u₀ u₁ u₂) (q : Separate (l ++ m)) (a : Fresh l r u₀) (b : Fresh m s u₁) :
    Fresh (l ++ m) (r ++ s) u₂ := by
  refine ⟨together q a.clean b.clean a.refines b.refines,a.refines.append b.refines,?_,?_,?_⟩
  · intro α
    rw [(times G α).add p]
    have := a.once α
    have := b.once α
    by_cases k : 0 < (times G α).count u₀
    · by_cases j : 0 < (times G α).count u₁
      · exact (disjoint q (a.input α k) (b.input α j)).elim
      omega
    omega
  · intro α h
    rw [(times G α).add p] at h
    apply below_iff.mpr
    by_cases k : 0 < (times G α).count u₀
    · exact .inl (a.input α k)
    exact .inr (b.input α (by omega))
  intro α h v
  rw [(times G α).add p] at h
  by_cases k : 0 < (times G α).count u₀
  · exact (below_iff.mp v).elim (a.output α k)
      (fun z => disjoint q (a.input α k) (b.refines.down z))
  have j : 0 < (times G α).count u₁ := by omega
  exact (below_iff.mp v).elim (fun z => disjoint q (a.refines.down z) (b.input α j))
    (b.output α j)

end Fresh

end Address

end Wiring

end
end WeakUnits.Cells.Plane
