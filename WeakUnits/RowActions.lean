module
public import WeakUnits.RectangularNerve

@[expose] public section

/-! # Rectangular faces compose exactly the traversed, nonempty strings -/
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

noncomputable def act (u : Increasing f) (v : (Rect.axes n).has g) : M.Row G a m s :=
  M.readRow G h (a := a) (m := m) (t := s)
    ((((M.select G h).rect a).act (x := (m,s)) (y := (k,t)) (f,g) ⟨u,v⟩).app (M.encode G h r))

theorem natural (u : Increasing f) (v : (Rect.axes n).has g) :
    ((act M G h r f g u v).grid M G).label M G =
      (F.nerve a).res (Rect.uniform f ((Rect.rho n).map g)) ((r.grid M G).label M G) :=
  congrArg Subtype.val (M.encode_read G h (a := a) (m := m) (t := s) _)

theorem node (u : Increasing f) (v : (Rect.axes n).has g) (i hi) :
    (act M G h r f g u v).obj i hi = r.obj _ (f.bound i hi) := by
  apply M.one
  refine ((F.spine_at a).obj (((act M G h r f g u v).grid M G).strip M G) i hi).symm.trans ?_
  let b := Rect.uniform f ((Rect.rho n).map g)
  have z := natural M G h r f g u v
  exact (congrArg ((F.nerve a).res (vertex _ i hi)) z).trans
    (((F.nerve a).comp (vertex _ i hi) b _).trans
      ((congrArg (fun p => (F.nerve a).res p ((r.grid M G).label M G)) (vertex_mul b i hi)).trans
        ((F.spine_at a).obj ((r.grid M G).strip M G) _ _)))

noncomputable def segment (i j : Nat) (w : i ≤ j) (b : j ≤ k) :=
  entry (K := F.nerve a) (X := Rect.block k ((Rect.rho n).obj t)) ((r.grid M G).label M G)
    (fun _ => (Rect.rho n).map g) i j w b

theorem column (u : Increasing f) (v : (Rect.axes n).has g) (i : Fin m) :
    ((act M G h r f g u v).col i).val.val =
      segment M G r g _ _ (Nat.le_of_lt (u.step i)) (f.bound _ i.isLt) := by
  let l := act M G h r f g u v
  let b := Rect.uniform f ((Rect.rho n).map g)
  let q := (r.grid M G).label M G
  refine ((F.spine_at a).col ((l.grid M G).strip M G) i).symm.trans ?_
  refine (congrArg ((F.nerve a).res (Strings.column _ i)) (natural M G h r f g u v)).trans ?_
  exact (part_adj (K := F.nerve a) (x := (Rect.rho n).obj s) (n := m)
    ((F.nerve a).res b q) i).symm.trans
    (part_res (K := F.nerve a) (X := Rect.block k ((Rect.rho n).obj t)) q
      (fun _ => (Rect.rho n).map g) f (Nat.le_succ i.val) i.isLt)

end Row
end Mark
end Family
end WeakUnits.Cells
