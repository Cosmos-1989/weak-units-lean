module
public import WeakUnits.TaggedArrows

@[expose] public section

/-! # Evaluating a strict enriched category column by column -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace Tests
variable (P : Tests V n) (A : Enriched V)

abbrev family (a b : A.Obj) := P.nerve (A.hom a b)
abbrev Column (x : (theta n).Obj) := Arrow (P.family A) x

def col {a b : A.Obj} (t : V.Hom (P.shape x) (A.hom a b)) : P.Column A x :=
  ⟨a,b,t⟩

def combine (p q : P.Column A x) : P.Column A x := by
  classical
  exact if h : p.dst = q.src then
    P.col A (A.mul p.val (q.get h.symm rfl))
  else p

theorem combine_col {a b c : A.Obj} (f : V.Hom (P.shape x) (A.hom a b))
    (g : V.Hom (P.shape x) (A.hom b c)) :
    P.combine A (P.col A f) (P.col A g) = P.col A (A.mul f g) := by
  unfold combine
  rw [dite_eq_left (show (P.col A f).dst = (P.col A g).src from rfl)]
  rfl

theorem res_col {a b : A.Obj} (u : (theta n).hom x y) (f : V.Hom (P.shape y) (A.hom a b)) :
    (P.col A f).res u = P.col A (V.mul (P.on u) f) := rfl

def columns : Interval.Enriched (theta n) where
  connected := (Collapse.thetaClosed n).connected
  Obj := A.Obj
  hom := Arrow.total (P.family A)
  src := Arrow.src
  dst := Arrow.dst
  unit := fun {x} a => P.col A (A.identity (P.shape x) a)
  mul := P.combine A
  src_unit _ := rfl
  dst_unit _ := rfl
  source := by
    rintro x ⟨a,b,f⟩ ⟨b',c,g⟩ h
    change b = b' at h; cases h
    have u := congrArg Arrow.src (P.combine_col A f g)
    exact u
  target := by
    rintro x ⟨a,b,f⟩ ⟨b',c,g⟩ h
    change b = b' at h; cases h
    have u := congrArg Arrow.dst (P.combine_col A f g)
    exact u
  left := by
    rintro x ⟨a,b,f⟩
    exact (P.combine_col A _ f).trans (congrArg (P.col A) (A.left f))
  right := by
    rintro x ⟨a,b,f⟩
    exact (P.combine_col A f _).trans (congrArg (P.col A) (A.right f))
  assoc := by
    rintro x ⟨a,b,f⟩ ⟨b',c,g⟩ ⟨c',d,h⟩ u v
    change b = b' at u; change c = c' at v
    cases u; cases v
    change P.combine A (P.combine A (P.col A f) (P.col A g)) (P.col A h) =
      P.combine A (P.col A f) (P.combine A (P.col A g) (P.col A h))
    erw [combine_col, combine_col, combine_col, combine_col, A.assoc]
  domain _ _ := rfl
  codomain _ _ := rfl
  id_res f a := congrArg (P.col A) (A.pre_id (P.on f) a)
  mul_res := by
    rintro x y u ⟨a,b,f⟩ ⟨b',c,g⟩ e
    change b = b' at e; cases e
    exact (congrArg (Arrow.res u) (P.combine_col A f g)).trans
      ((congrArg (P.col A) (A.pre_mul (P.on u) f g)).trans (P.combine_col A _ _).symm)

theorem strict_columns (h : P.Dense) :
    StrictSegal (Support.thetaSystem (n+1)) (P.columns A).nerve :=
  Strings.nerve_strict (P.columns A) (Strings.theta_constant n)
    (Arrow.strict (Strings.theta_constant n) fun a b => h.strict (A.hom a b))

end Tests
end
end WeakUnits.StrictTower
