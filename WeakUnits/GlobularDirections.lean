module
public import WeakUnits.StrictIdentityCells

@[expose] public section

/-! # The direction of a product in an iterated enrichment -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {F : Family V} {n k i j : Nat}

/-- The graph of the i-th composition of k-cells of a strict n-category.
The geometric range is i < k ≤ n. -/
def productAt : ∀ (n k _i : Nat) (A : (strict n).Obj),
    (cells n k).obj A → (cells n k).obj A → (cells n k).obj A → Prop
  | 0, _, _, _, _, _, _ => False
  | _+1, 0, _, _, _, _, _ => False
  | n+1, k+1, 0, A, a, b, c => Across (pairs n k) A a b c
  | n+1, k+1, i+1, A, a, b, c =>
    Within (cells n k) (productAt n k i) A a b c

/-- The i-dimensional end of a k-cell, obtained by reading off the
outer objects until one reaches the requested direction. -/
def endAt : ∀ (n k i : Nat), i < k → Bool → ∀ A : (strict n).Obj,
    (cells n k).obj A → (cells n i).obj A
  | 0, _, _, _, _, _, s => s
  | _+1, _+1, 0, _, e, _, s => if e then s.dst else s.src
  | n+1, k+1, i+1, h, e, _, s => ⟨s.src,s.dst,endAt n k i (Nat.lt_of_succ_lt_succ h) e _ s.term⟩

abbrev axis₃ (A : (strict 4).Obj) := productAt 4 4 3 A

theorem top_end (n : Nat) (A : (strict n).Obj) (s : (cells n (k+1)).obj A) (e : Bool) :
    endAt n (k+1) k (Nat.lt_succ_self k) e A s = side n k e A s := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => exact congrArg (Slot.mk s.src s.dst) (ih _ s.term)

/-- Pointwise relations on a family of cells. -/
abbrev Law (F : Family V) := ∀ A : V.Obj, F.obj A → F.obj A → F.obj A → Prop

structure Coherent (p : Pairing F) (R : Law F) : Prop where
  unique : ∀ {A a b c d}, R A a b c → R A a b d → c = d
  assoc : ∀ {A a b c u v}, R A a b u → R A b c v → ∃ w, R A u c w ∧ R A a v w
  natural : ∀ {A B a b c} (f : V.Hom A B), R A a b c →
    R B (F.map f a) (F.map f b) (F.map f c)
  joint : ∀ {A B a b c x y z}, R A a b c → R B x y z →
    R (V.pair A B) (p.pair a x) (p.pair b y) (p.pair c z)

def Exchange (P Q : Law F) : Prop :=
  ∀ {A a b c d x y z t}, Q A a b x → Q A c d y → P A a c z → P A b d t →
    ∃ w, P A x y w ∧ Q A z t w

theorem fits (s : k ≤ n) (h : i < k) {A : (strict n).Obj} {a b : (cells n k).obj A} :
    (∃ c, productAt n k i A a b c) ↔
      endAt n k i h true A a = endAt n k i h false A b := by
  induction n generalizing k i with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      change Enriched (strict n) at A
      change Slot (cells n k) A at a b
      obtain ⟨u,v,f⟩ := a
      obtain ⟨w,z,g⟩ := b
      cases i with
      | zero =>
        constructor
        · rintro ⟨_,_,_,_,_,_,r,r',_⟩
          exact (Slot.mk.inj r).2.1.trans (Slot.mk.inj r').1.symm
        intro e
        change v = w at e
        subst w
        exact ⟨_,u,v,z,f,g,rfl,rfl,rfl⟩
      | succ i =>
        constructor
        · rintro ⟨t,r⟩
          change Within (cells n k) (productAt n k i) A _ _ t at r
          obtain ⟨l,m,x,y,c,r,r',_,p⟩ := r
          rw [r,r']
          exact congrArg (Slot.mk l m) ((ih (Nat.le_of_succ_le_succ s)
            (Nat.lt_of_succ_lt_succ h)).mp ⟨c,p⟩)
        intro e
        change Slot.mk (F := cells n i) (A := A) u v
          (endAt n k i (Nat.lt_of_succ_lt_succ h) true _ f) =
          Slot.mk w z (endAt n k i (Nat.lt_of_succ_lt_succ h) false _ g) at e
        obtain ⟨rfl,rfl,t⟩ := Slot.mk.inj e
        obtain ⟨q,r⟩ := (ih (Nat.le_of_succ_le_succ s)
          (Nat.lt_of_succ_lt_succ h)).mpr (eq_of_heq t)
        exact ⟨_,u,v,f,g,q,rfl,rfl,rfl,r⟩

end
end WeakUnits.StrictTower.Globes
