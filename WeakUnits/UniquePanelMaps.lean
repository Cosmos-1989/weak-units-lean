module
public import WeakUnits.SeparatedColumnLabels

@[expose] public section

/-! # Thinness of every pure two-dimensional refinement category -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

open Native.String
variable {p : Alphabet.Word (FreeSource.two G)}
variable {u : Nat} {t : Label G Y} (D : Widths U)
    {e e' : Pick (site 1) Y.outer P.shape l u}

theorem entry_unique (w : u ≤ Y.outer.len) (h : FullSelection e) (g : FullSelection e')
    (j : Fin Y.outer.len) (a : l ≤ j.val) (b : j.val < u)
    (k : entryAt t w e j.val a b = entryAt t w e' j.val a b) :
    (e j a b).val = (e' j a b).val := by
  let s := entryAt t w e' j.val a b
  let f : Band.Refines P (Y.slot j) s (row t j) :=
    ⟨Theta.Hom.outer (e j a b).val,(e j a b).property.1,(h j a b).1,k⟩
  let r : Band.Refines P (Y.slot j) s (row t j) :=
    ⟨Theta.Hom.outer (e' j a b).val,(e' j a b).property.1,(g j a b).1,rfl⟩
  exact Interval.OrdinalShape.ext (congrArg Band.Refines.arrow (Band.Refines.unique f r))

include D in
theorem inner_unique (s : Label G Y)
    {f g : Theta.Hom X.outer Y.outer} (p : (site 2).has f) (q : (site 2).has g)
    (a : (Support.thetaSystem 2).active f) (b : (Support.thetaSystem 2).active g)
    (k : f.outer = g.outer)
    (c : Panel.restrict (X := X) f p s = Panel.restrict (X := X) g q s) : f = g := by
  rcases f with ⟨r,f⟩
  rcases g with ⟨v,g⟩
  change r = v at k
  subst v
  refine Theta.Hom.ext ?_ ?_
  · rfl
  intro i j u _
  let e := picked (W := site 1) (X := X.outer) (Y := Y.outer) ⟨r,f⟩ p i
  let e' := picked (W := site 1) (X := X.outer) (Y := Y.outer) ⟨r,g⟩ q i
  have h : FullSelection (Y := Y) (P := X.slot i) e := fun j s t => a.2 i j ⟨s,t⟩
  have l : FullSelection (Y := Y) (P := X.slot i) e' := fun j s t => b.2 i j ⟨s,t⟩
  have z := rigid_prefix (t := s) D (r.bound _ i.isLt) h l (p.1.step i) (Nat.le_refl _)
    (congrArg (fun a : Label G X => row a i) c)
  exact entry_unique (t := s) _ h l j u.1 u.2 (z j.val u.1 u.2)

include D in
theorem thin {s : Label G X} (f g : Ref s t) : f = g :=
  Ref.ext (inner_unique D t f.pos g.pos f.act g.act
    (Ref.unique_outer D f g) (f.eq.trans g.eq.symm))

end
end WeakUnits.Cells.Plane.Tiling
