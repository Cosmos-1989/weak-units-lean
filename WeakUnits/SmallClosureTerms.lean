module
public import WeakUnits.BoundedSegalTests

@[expose] public section

/-! # Small codes for closures under chosen extensions -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}
variable {I : Type} {A : Space.{0} n} {J : I → Test n}
  {g : Hom A X} {h : ∀ i, Extends (J i).face X}

/-- A term remembers the input to an extension, but the input need not be natural.
Only terms admitting an evaluation are used. -/
inductive Term (A : Space.{0} n) (J : I → Test n) : Shape n → Nat → Type where
  | seed {p : Shape n} {k : Nat} (a : A.pt p k) : Term A J p k
  | cell {p : Shape n} {k : Nat} (i : I) (input : ∀ q l, (J i).face.obj.pt q l → Term A J q l)
      (x : (J i).space.pt p k) : Term A J p k

def Term.res (b : Op p q) (s : Delta k l) : Term A J q l → Term A J p k
  | .seed a => .seed (A.res b s a)
  | .cell i input x => .cell i input ((J i).space.res b s x)

inductive Evaluates (g : Hom A X) (h : ∀ i, Extends (J i).face X) :
    ∀ {p k}, Term A J p k → X.pt p k → Prop where
  | seed {p : Shape n} {k : Nat} (a : A.pt p k) : Evaluates g h (.seed a) (g.app a)
  | cell {p : Shape n} {k : Nat} (i : I) (input : ∀ q l, (J i).face.obj.pt q l → Term A J q l)
      (v : Hom (J i).face.obj X)
      (e : ∀ {q l} (y : (J i).face.obj.pt q l), Evaluates g h (input q l y) (v.app y))
      (x : (J i).space.pt p k) :
      Evaluates g h (.cell i input x) ((h i v).choose.app x)

theorem Evaluates.unique {t : Term A J p k} {x y : X.pt p k}
    (d : Evaluates g h t x) (e : Evaluates g h t y) : x = y := by
  induction d with
  | seed a => cases e; rfl
  | cell i input v d x ih =>
    cases e with
    | cell _ _ w e _ =>
      have : v = w := Hom.ext fun y => ih y (e y)
      subst w
      rfl

theorem Evaluates.res {t : Term A J q l} {x : X.pt q l} (d : Evaluates g h t x)
    (b : Op p q) (s : Delta k l) : Evaluates g h (t.res b s) (X.res b s x) := by
  cases d with
  | seed a => rw [← g.nat]; exact .seed _
  | cell i input v e x => rw [← (h i v).choose.nat]; exact .cell i input v e _

end
end WeakUnits.Rezk.Kan.Basis
