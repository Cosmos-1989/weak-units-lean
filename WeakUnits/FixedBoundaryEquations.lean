module
public import WeakUnits.FixedBoundaryProducts

@[expose] public section

/-! # Equality within the specified output fibre and transport along a square -/
namespace WeakUnits.StrictTower.Globes.Boundary
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
noncomputable section
variable {B B' : (strict 3).Obj} {A A' : (strict 4).Obj}

namespace Rule
variable {s : Low B A} {s' : Low B' A'} {i j : Fin 4} {p q r t x y z w o : Ends B}

theorem assoc (l : Rule s i p q x) (m : Rule s i q r y)
    (u : Rule s i x r o) (v : Rule s i p y o)
    (a : Between s p) (b : Between s q) (c : Between s r) :
    u.mul (l.mul a b) c = v.mul a (m.mul b c) :=
  Subtype.ext (Globes.product_assoc (Nat.le_refl 4) i.isLt
    (l.graph a b) (m.graph b c) (u.graph _ _) (v.graph _ _))

theorem interchange (ij : i < j) (l : Rule s j p q x) (m : Rule s j r t y)
    (f : Rule s i p r z) (g : Rule s i q t w) (u : Rule s i x y o) (v : Rule s j z w o)
    (a : Between s p) (b : Between s q) (c : Between s r) (d : Between s t) :
    u.mul (l.mul a b) (m.mul c d) = v.mul (f.mul a c) (g.mul b d) :=
  Subtype.ext (product_interchange (Nat.le_refl 4) j.isLt (show i.val < j.val from ij)
    (l.graph a b) (m.graph c d) (f.graph a c) (g.graph b d) (u.graph _ _) (v.graph _ _))

variable (g : (strict 3).Hom B B') (G : (strict 4).Hom A A')

theorem image (h : Rule s i p q r)
    (comm : ∀ b, (cells 4 3).map G (include₃ s b) = include₃ s' ((cells 3 3).map g b)) :
    Rule s' i (p.map g) (q.map g) (r.map g) := by
  unfold Rule at *
  split at h <;> rename_i e
  · rw [ite_eq_left e]
    exact ⟨congrArg ((cells 3 3).map g) h.1,congrArg ((cells 3 3).map g) h.2.1,congrArg ((cells 3 3).map g) h.2.2⟩
  rw [ite_eq_right e]
  intro t
  have v := product_map (by decide : 3 ≤ 4) (show i.val < 3 by omega) G (h t)
  rw [comm,comm,comm] at v
  exact v

theorem image_mul (h : Rule s i p q r)
    (h' : Rule s' i (p.map g) (q.map g) (r.map g))
    {a : Between s p} {b : Between s q} {a' : Between s' (p.map g)} {b' : Between s' (q.map g)}
    (l : (cells 4 4).map G a.val = a'.val) (m : (cells 4 4).map G b.val = b'.val) :
    (cells 4 4).map G (h.mul a b).val = (h'.mul a' b').val := by
  have v := product_map (Nat.le_refl 4) i.isLt G (h.graph a b)
  rw [l,m] at v
  exact (coherent (Nat.le_refl 4) i.isLt).unique v (h'.graph _ _)

end Rule

end
end WeakUnits.StrictTower.Globes.Boundary
