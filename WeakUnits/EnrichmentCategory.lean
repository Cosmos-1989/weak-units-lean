module
public import WeakUnits.ExtractedIsomorphisms
public import WeakUnits.EnrichedRoundtrip
public import WeakUnits.FibreDKCriterion

@[expose] public section

/-! # The category described directly by the recursive enriched definition -/
namespace WeakUnits.Cells.Native.Enrichment
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
/-- All homs and operations are given before assembly into a tower. -/
structure Category (n : Nat) where
  O : Type
  hom : O → O → Model n
  op : Operation hom
  units : Unital op

structure Functor (A B : Category n) where
  obj : A.O → B.O
  arr : ∀ x y, Arrow (A.hom x y) (B.hom (obj x) (obj y))
  mult : ∀ {M : Model n} {x y z : A.O} (p : Arrow M (A.hom x y)) (q : Arrow M (A.hom y z)),
    ((pair p q).seq (A.op.mul x y z)).seq (arr x z) =
      (pair (p.seq (arr x y)) (q.seq (arr y z))).seq (B.op.mul (obj x) (obj y) (obj z))
  unit : ∀ x (p : Vertex (A.hom x x)), Weak A.op p → Weak B.op (app (arr x x) p)

variable {A B C D : Category n}
namespace Functor

def DK (F : Functor A B) :=
  (∀ y, ∃ x, Extraction.Isomorphic B.op (F.obj x) y) ∧
  ∀ x y, (F.arr x y).read.DK

theorem ext {F G : Functor A B} (e : F.obj = G.obj) (d : HEq F.arr G.arr) : F = G := by
  cases F
  cases G
  cases e
  cases d
  rfl

theorem same {F G : Functor A B} (e : F.obj = G.obj)
    (d : ∀ x y, HEq (F.arr x y) (G.arr x y)) : F = G := by
  cases F
  cases G
  cases e
  exact ext rfl (heq_of_eq (funext fun x => funext fun y => eq_of_heq (d x y)))

end Functor

theorem left_id {X Y : Model n} (p : Arrow X Y) : (Globular.Arrow.id X).seq p = p :=
  (Globular.source n).left p

theorem right_id {X Y : Model n} (p : Arrow X Y) : p.seq (Globular.Arrow.id Y) = p :=
  (Globular.source n).right p

theorem assoc {X Y Z W : Model n} (p : Arrow X Y) (q : Arrow Y Z) (l : Arrow Z W) :
    (p.seq q).seq l = p.seq (q.seq l) :=
  (Globular.source n).assoc p q l

end
end WeakUnits.Cells.Native.Enrichment
