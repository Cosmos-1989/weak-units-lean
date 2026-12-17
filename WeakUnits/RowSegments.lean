module
public import WeakUnits.RowActions

@[expose] public section

/-! # The nonunital recursion for rectangular restriction and the empty row -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
open Theta.Positive
namespace Family
namespace Mark
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    {x y : (theta n).Obj} {X Y : Shape (theta n)}

variable {t s : (Rect.product n).Obj} {m k : Nat} (h : d < 4)
namespace Row
variable (r : M.Row G a k t) (f : Pasting.Arrow m k) (u : Increasing f)
    (g : (Rect.product n).hom s t) (v : (Rect.axes n).has g)

theorem single (i : Fin k) :
    segment M G r g i.val (i.val+1) (Nat.le_succ _) i.isLt =
      (homs (C := theta n) (F.nerve a)).res ((Rect.rho n).map g) (r.col i).val.val := by
  have z := entry_edge (K := F.nerve a) (X := Rect.block k ((Rect.rho n).obj t))
    ((r.grid M G).label M G) (fun _ => (Rect.rho n).map g) i
  refine z.trans ?_
  erw [Strip.on_edge]
  exact congrArg ((homs (C := theta n) (F.nerve a)).res ((Rect.rho n).map g))
    ((F.spine_at a).col ((r.grid M G).strip M G) _)

theorem split (i j l : Nat) (w : i < j) (b : j < l) (e : l ≤ k) :
    segment M G r g i l (Nat.le_of_lt (Nat.lt_trans w b)) e =
      Strings.product (F.spine_at a) (x := (Rect.rho n).obj s)
        (segment M G r g i j (Nat.le_of_lt w) (Nat.le_trans (Nat.le_of_lt b) e))
        (segment M G r g j l (Nat.le_of_lt b) e) :=
  (entry_product (F.spine_at a) ((r.grid M G).label M G) (fun _ => (Rect.rho n).map g)
    i j l (Nat.le_of_lt w) (Nat.le_of_lt b) e).symm

def empty (p : A.X a) (t : (Rect.product n).Obj) : M.Row G a 0 t :=
  ⟨fun _ _ => p,fun i => Fin.elim0 i⟩

theorem empty_one (p q : M.Row G a 0 t)
    (e : p.obj 0 (Nat.le_refl _) = q.obj 0 (Nat.le_refl _)) : p = q := by
  have l : p.obj = q.obj := by
    funext i hi
    cases Nat.eq_zero_of_le_zero hi
    exact e
  cases p
  cases q
  cases l
  congr 1
  exact funext fun i => Fin.elim0 i

theorem empty_all (p : M.Row G a 0 t) : empty M G (p.obj 0 (Nat.le_refl _)) t = p :=
  empty_one M G _ _ rfl

theorem empty_natural (v : (Rect.axes n).has g) (p : A.X a) :
    act M G h (empty M G p t) (Pasting.Arrow.ident 0) g (Increasing.ident _) v =
      empty M G p s := empty_one M G _ _ (node M G h _ _ _ _ _ _ _)

end Row
end Mark
end Family
end WeakUnits.Cells
