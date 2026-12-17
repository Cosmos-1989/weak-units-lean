module
public import WeakUnits.PositiveRestriction

@[expose] public section

/-! # The exact coproduct of products describing the positive nerve -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
open Theta.Positive
namespace Family
namespace Mark
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    {x y : (theta n).Obj} {X Y : Shape (theta n)}

structure Grid (a : B) (X : Shape (theta n)) where
  obj : ∀ i, i ≤ X.len → A.X a
  col : ∀ j : Fin X.len, {t :
    (M.inside.nerve (Ends (obj j.val (Nat.le_of_lt j.isLt)) (obj (j.val+1) j.isLt))).obj
      (X.slot j) // G.has t}

namespace Grid

noncomputable def strip (p : M.Grid G a X) : Strip (C := theta n) (F.nerve a) X where
  obj i h := M.val (p.obj i h)
  col j := (p.col j).val.val
  left j := (p.col j).val.property.1
  right j := (p.col j).val.property.2

theorem faithful (p q : M.Grid G a X) (h : p.strip M G = q.strip M G) : p = q := by
  have e : p.obj = q.obj := funext fun i => funext fun hi =>
    M.one _ (congrArg (fun t => Strip.obj t i hi) h)
  cases p
  cases q
  cases e
  congr 1
  exact funext fun j => Subtype.ext (Subtype.ext (congrArg (fun t => Strip.col t j) h))

noncomputable def label (p : M.Grid G a X) := (F.spine_at a).build (p.strip M G)

theorem injective :
    Function.Injective (label M G (a := a) (X := X)) :=
  fun p q e => faithful M G p q (((F.spine_at a).read _).symm.trans
    ((congrArg (Strip.read _ (X := X)) e).trans ((F.spine_at a).read _)))

theorem valid (p : M.Grid G a X) (h : d < 4) :
    (M.select G h).has (a := a) (x := X) (p.label M G) :=
  ⟨p.obj,(F.spine_at a).obj (p.strip M G),fun j =>
    ⟨(p.col j).val,(p.col j).property,((F.spine_at a).col (p.strip M G) j).symm⟩⟩

end Grid

noncomputable def View.grid {t : (F.nerve a).obj X} (p : M.View G a t) : M.Grid G a X :=
  ⟨p.node,fun j => ⟨(p.slot j).choose,(p.slot j).choose_spec.1⟩⟩

theorem View.label {t : (F.nerve a).obj X} (p : M.View G a t) :
    (p.grid M G).label M G = t :=
  (F.spine_at a).one (((F.spine_at a).read _).trans
    (Strip.ext (fun i hi => (p.vertex i hi).symm) (fun j => (p.slot j).choose_spec.2)))

theorem grid_formula (h : d < 4) (a : B) (X : Shape (theta n)) (t : (F.nerve a).obj X) :
    (M.select G h).has (a := a) (x := X) t ↔
    ∃ p : M.Grid G a X, p.label M G = t ∧ ∀ q, q.label M G = t → q = p := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.grid M G,p.label M G,fun _ e => Grid.injective M G (e.trans (p.label M G).symm)⟩
  rintro ⟨p,rfl,_⟩
  exact p.valid M G h

end Mark
end Family
end WeakUnits.Cells
