module
public import WeakUnits.EnrichmentCategory

@[expose] public section

/-! # Strict weak-unit-preserving functors form a small-hom relative category -/
namespace WeakUnits.Cells.Native.Enrichment
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
variable {A B C D : Category n} {M : Model n} {t : (theta n).Obj} {x y z : A.O}
namespace Functor
def id (A : Category n) : Functor A A where
  obj := fun x => x
  arr _ _ := Globular.Arrow.id _
  mult p q := by rw [right_id,right_id,right_id]
  unit x p u := by rw [app_id]; exact u

def seq (F : Functor A B) (G : Functor B C) : Functor A C where
  obj x := G.obj (F.obj x)
  arr x y := (F.arr x y).seq (G.arr (F.obj x) (F.obj y))
  mult p q := by
    rw [← assoc,F.mult,G.mult,assoc,assoc]
  unit x p u := by
    rw [app_comp]
    exact G.unit _ _ (F.unit x p u)

theorem id_seq (F : Functor A B) : (id A).seq F = F :=
  same rfl (fun x y => heq_of_eq (left_id (F.arr x y)))

theorem seq_id (F : Functor A B) : F.seq (id B) = F :=
  same rfl (fun x y => heq_of_eq (right_id (F.arr x y)))

theorem seq_assoc (F : Functor A B) (G : Functor B C) (K : Functor C D) :
    (F.seq G).seq K = F.seq (G.seq K) :=
  same rfl (fun x y => heq_of_eq (assoc (F.arr x y) (G.arr (F.obj x) (F.obj y))
    (K.arr (G.obj (F.obj x)) (G.obj (F.obj y)))))

end Functor

def relative (n : Nat) : Ordinary.Relative.{1,0} where
  Obj := Category n
  Hom := Functor
  one := Functor.id
  mul := Functor.seq
  left := Functor.id_seq
  right := Functor.seq_id
  assoc := Functor.seq_assoc
  weak := Functor.DK

end
end WeakUnits.Cells.Native.Enrichment
