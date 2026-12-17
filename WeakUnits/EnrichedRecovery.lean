module
public import WeakUnits.EnrichedFunctor

@[expose] public section

/-! # Unit and binary face formulas in a wreath nerve -/
namespace WeakUnits.Interval.Enriched
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath
variable {C : Cat} {A B D : Enriched C} {x y z : C.Obj} {X Y : Shape C} {m n : Nat}

theorem identity_at (p : A.Panel (pt C)) :
    arrowAt A (p.res ((wreath C).last (susp x))) = A.unit (x := x) (objectAt A p) :=
  (((p.along (A.pick ((wreath C).last (susp x)) (0 : Fin 1))).vertices 0
    (Nat.zero_le _))).trans (congrArg A.unit (p.vertex _ _ _))

theorem ray_at (p : A.Panel X) (u : Pick x X) (i j h k) :
    arrowAt A (p.res (ray u i j h k)) = (p.along u).part i j h k :=
  p.column (ray u i j h k) (i := (0 : Fin 1)) u (fun _ _ => rfl)

theorem two_at (p : A.Panel (rep x 2)) :
    arrowAt A (p.res (ray (allId x 2) 0 2 (Nat.zero_le _) (Nat.le_refl _))) =
      A.mul (p.col (0 : Fin 2)) (p.col (1 : Fin 2)) := by
  let u := allId x 2
  have a (j : Fin 2) : (p.along u).edge j = p.col j := (p.edge _ _).trans (A.hom.ident _)
  exact (ray_at p u _ _ _ _).trans (((p.along u).join 0 1 2 (by decide) (by decide)
    (Nat.le_refl _)).2.symm.trans (both A.mul (a 0) (a 1)))

def pair {a b : A.hom.obj x} (h : A.dst a = A.src b) : A.Panel (rep x 2) where
  obj i _ := if i = 0 then A.src a else if i = 1 then A.dst a else A.dst b
  col i := if i.val = 0 then a else b
  src := by
    intro i
    change Fin 2 at i
    have u : i = 0 ∨ i = 1 := by omega
    rcases u with rfl|rfl
    · rfl
    exact h.symm
  dst := by
    intro i
    change Fin 2 at i
    have u : i = 0 ∨ i = 1 := by omega
    rcases u with rfl|rfl <;> rfl

namespace Recover
variable (f : NatMap A.nerve B.nerve)

noncomputable def onObjects (t : A.Obj) := objectAt B (f.app (objectPanel A t))

noncomputable def onArrows : NatMap A.hom B.hom :=
  (arrowIso A).inv.seq ((f.pull (suspension C)).seq (arrowIso B).to)

theorem obj (p : A.Panel (pt C)) : onObjects f (objectAt A p) = objectAt B (f.app p) :=
  congrArg (fun v => objectAt B (f.app v)) (object_one A rfl)

theorem hom (p : A.Panel (susp x)) :
    (onArrows f).app (arrowAt A p) = arrowAt B (f.app p) :=
  congrArg (fun v => arrowAt B (f.app v)) (arrow_one A rfl)

theorem on_point (p : A.Panel X) (g : Theta.Hom (pt C) X) :
    onObjects f (objectAt A (p.res g)) = objectAt B ((f.app p : B.Panel X).res g) :=
  (obj f _).trans (congrArg (objectAt B) (f.natural g p))

theorem on_single (p : A.Panel X) (g : Theta.Hom (susp x) X) :
    (onArrows f).app (arrowAt A (p.res g)) = arrowAt B ((f.app p : B.Panel X).res g) :=
  (hom f _).trans (congrArg (arrowAt B) (f.natural g p))

theorem on_node (p : A.Panel X) (i hi) :
    onObjects f (p.obj i hi) = (f.app p : B.Panel X).obj i hi :=
  on_point f p (vertex _ i hi)

theorem on_col (p : A.Panel X) (j) : (onArrows f).app (p.col j) = (f.app p : B.Panel X).col j :=
  (congrArg (onArrows f).app (at_column A p j).symm).trans
    ((on_single f p (column _ j)).trans (at_column _ _ _))

end Recover
end WeakUnits.Interval.Enriched
