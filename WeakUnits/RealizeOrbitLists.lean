module
public import WeakUnits.ComposableOrbits

@[expose] public section

/-! # Positive lists of square classes recover the actual composable factors uniquely -/
namespace WeakUnits.Rewriting.Syntax
open Words Orders
variable {P : Rules} {Z : Three P}
variable {a b : Cell3 Z} {p q : List (Cell3 Z)} {l k : Steps3 Z} {K L : List Nat}

variable {s : List (Steps3 Z → Prop)}

theorem recover_blocks (u : (model3 Z).presents a l) (h : Blocks (orbitModel Z) l K s) :
    ∃ p, Blocks (model3 Z) l K p ∧ classes p = s := by
  obtain ⟨p,g⟩ := Blocks.exists_list u h.nonempty.1 h.positions
  exact ⟨p,g,(block_classes g).unique h⟩

theorem change_word (u : (model3 Z).presents a l) (t : orbit l k) :
    (model3 Z).presents a k := by
  change Cell3.Presents a k
  rw [presents_as_orbit u]
  exact t

theorem factors_unique (u : (model3 Z).presents a l) :
    decomposes l s ↔ ∃ p, Product (top3 Z) p a ∧ classes p = s ∧
      ∀ q, Product (top3 Z) q a → classes q = s → q = p := by
  constructor
  · rintro ⟨k,K,h,g⟩
    have v := change_word u h
    obtain ⟨p,c,rfl⟩ := recover_blocks v (split_iff.mp g)
    have f := (top3 Z).product_iff.mpr ⟨_,_,v,c⟩
    exact ⟨p,f,rfl,fun _ t e => (faithful_products t f).mp e⟩
  rintro ⟨p,t,rfl,_⟩
  exact read_product u t

theorem actual_refinement (u : (model3 Z).presents a l)
    (f : Product (top3 Z) p a) (g : Product (top3 Z) q a) :
    refines l (classes p) (classes q) ↔ Finer (model3 Z) a p q := by
  constructor
  · rintro ⟨k,K,L,r,h,t,v⟩
    have e := change_word u r
    obtain ⟨p',c,e₁⟩ := recover_blocks e (split_iff.mp h)
    obtain ⟨q',d,e₂⟩ := recover_blocks e (split_iff.mp t)
    obtain rfl := (faithful_products ((top3 Z).product_iff.mpr ⟨_,_,e,c⟩) f).mp e₁
    obtain rfl := (faithful_products ((top3 Z).product_iff.mpr ⟨_,_,e,d⟩) g).mp e₂
    exact ⟨_,_,_,e,c,d,v⟩
  rintro ⟨k,K,L,r,h,t,v⟩
  exact ⟨k,K,L,orbit_iff.mpr (orbit_eq.mp
    ((presents_as_orbit u).symm.trans (presents_as_orbit r))),
      split_iff.mpr (block_classes h),split_iff.mpr (block_classes t),v⟩

end WeakUnits.Rewriting.Syntax
