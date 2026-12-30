module
public import WeakUnits.EnrichedTruncationDK
public import WeakUnits.EnrichedProductChoice

@[expose] public section

/-! # Strict multiplicative maps before imposing the outer unit condition -/
namespace WeakUnits.Cells.Native.Enrichment
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
open RealizedProduct (Same Inverse together)
open Tower.Tensor
noncomputable section
variable {n : Nat} {X Y : Model n}
open Selection (on_point)
variable {A B C : Category n} {x y z : A.O}
open Actions (Class rep mult identity valueAt)
variable {M : Model n}
structure Multiplicative (A B : Category n) where
  obj : A.O → B.O
  arr : ∀ x y, Arrow (A.hom x y) (B.hom (obj x) (obj y))
  mult : ∀ {M : Model n} {x y z : A.O} (p : Arrow M (A.hom x y)) (q : Arrow M (A.hom y z)),
    ((pair p q).seq (A.op.mul x y z)).seq (arr x z) =
      (pair (p.seq (arr x y)) (q.seq (arr y z))).seq (B.op.mul (obj x) (obj y) (obj z))

def forget (F : Functor A B) : Multiplicative A B := ⟨F.obj,F.arr,F.mult⟩

namespace Multiplicative
variable (F : Multiplicative A B)

def Preserves := ∀ x (p : Vertex (A.hom x x)), Weak A.op p → Weak B.op (app (F.arr x x) p)

def toFunctor (e : F.Preserves) : Functor A B := ⟨F.obj,F.arr,F.mult,e⟩

theorem extends_iff : F.Preserves ↔ ∃ f : Functor A B, forget f = F := by
  refine ⟨fun e => ⟨F.toFunctor e,rfl⟩,?_⟩
  rintro ⟨f,rfl⟩
  exact f.unit

theorem respects {t : (theta n).Obj} (p : At (A.hom x y) t) (q : At (A.hom y z) t) :
    app (F.arr x z) (times A.op p q) =
      times B.op (app (F.arr x y) p) (app (F.arr y z) q) := by
  have e := F.mult (x := x) (y := y) (z := z)
    (first (A.hom x y) (A.hom y z)) (second _ _)
  have d := congrArg (fun f => app f (join p q)) e
  simp only [app_comp,app_pair,fst,snd] at d
  exact d

end Multiplicative

end
end WeakUnits.Cells.Native.Enrichment
