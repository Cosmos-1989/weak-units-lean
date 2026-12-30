module
public import WeakUnits.WithinCoherence

@[expose] public section

/-! # Strict products in every direction of every globular dimension -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {F : Family V} {n k i j : Nat}

theorem coherent (s : k ≤ n) (h : i < k) :
    Coherent (pairs n k) (productAt n k i) := by
  induction n generalizing k i with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases i with
      | zero => exact across_coherent (globular n k) (pairs n k)
      | succ i => exact (ih (Nat.le_of_succ_le_succ s) (Nat.lt_of_succ_lt_succ h)).inside

theorem exchange (s : k ≤ n) (h : j < k) (t : i < j) :
    Exchange (F := cells n k) (productAt n k i) (productAt n k j) := by
  induction n generalizing k i j with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero => exact (coherent (Nat.le_of_succ_le_succ s) (Nat.lt_of_succ_lt_succ h)).cross
        | succ i =>
          exact Exchange.inside (F := cells n k)
            (P := productAt n k i) (Q := productAt n k j)
            (ih (Nat.le_of_succ_le_succ s) (Nat.lt_of_succ_lt_succ h)
              (Nat.lt_of_succ_lt_succ t))

variable {A : (strict n).Obj} {a b c d x y z t r u : (cells n k).obj A}

theorem product_assoc (s : k ≤ n) (h : i < k) (p : productAt n k i A a b x)
    (q : productAt n k i A b c y) (l : productAt n k i A x c r)
    (m : productAt n k i A a y u) : r = u := by
  have H := coherent s h
  obtain ⟨_,e,f⟩ := H.assoc p q
  exact (H.unique l e).trans (H.unique f m)

theorem product_interchange (s : k ≤ n) (h : j < k) (ij : i < j)
    (p : productAt n k j A a b x) (q : productAt n k j A c d y)
    (e : productAt n k i A a c z) (f : productAt n k i A b d t)
    (l : productAt n k i A x y r) (m : productAt n k j A z t u) : r = u := by
  obtain ⟨_,w,w'⟩ := exchange s h ij p q e f
  exact ((coherent s (Nat.lt_trans ij h)).unique l w).trans ((coherent s h).unique w' m)

theorem product_map {B : (strict n).Obj} (s : k ≤ n) (h : i < k)
    (g : (strict n).Hom A B) (p : productAt n k i A a b x) :
    productAt n k i B ((cells n k).map g a) ((cells n k).map g b) ((cells n k).map g x) :=
  (coherent s h).natural g p

theorem axis₃_exists {T : (strict 4).Obj} {x y : TopCells 4 T}
    (h : side 4 3 true T x = side 4 3 false T y) :
    ∃ z, axis₃ T x y z :=
  (fits (Nat.le_refl 4) (Nat.lt_succ_self 3)).mpr (by rwa [top_end,top_end])

end
end WeakUnits.StrictTower.Globes
