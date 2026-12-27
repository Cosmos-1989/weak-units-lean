module
public import WeakUnits.OuterUnivalence
public import WeakUnits.Truncation

@[expose] public section

/-! # Recognition of identity actions from binary diagrams in a complete target -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

open Cells
variable {B : Type} {d directions : Nat} {S : Signature B d directions} {U : Layer S}
  {L : Layer U.next} {i : Fin directions} {hi : i.val = d} {R : Parallel L} {a : B} {x y z : U.X a}

structure Comparison (A : Boundary (restrict W.step X) Z) (L : Layer U.next)
    (i : Fin directions) (hi : i.val = d) where
  point : ∀ {a}, U.X a → (ob X).obj 0
  label : ∀ {p}, L.X p → (arr X).obj 0
  source : ∀ {a} {x y : U.X a} (t : Cells.Hom L x y), (dom X).app (label t) = point x
  target : ∀ {a} {x y : U.X a} (t : Cells.Hom L x y), (cod X).app (label t) = point y
  triangles : ∀ {a} {x y z : U.X a} (s : Cells.Hom L x y) (t : Cells.Hom L y z),
    Tri X (label s) (label t) (label (Cells.times L i hi s t))
  onto : ∀ {a} (x y : U.X a) (f : (arr X).obj 0), (dom X).app f = point x →
    (cod X).app f = point y → ∃ s : Cells.Hom L x y, Same A (label s) f

namespace Comparison
variable (M : Comparison A L i hi)

def Detects (R : Parallel L) :=
  ∀ b (p q : L.X b), R b p q ↔ Same A (M.label p) (M.label q)

def UnitAt (x : U.X a) (s : Cells.Hom L x x) :=
  Same A (M.label s) ((one X).app (M.point x))

theorem find (x : U.X a) : ∃ s : Cells.Hom L x x, M.UnitAt x s :=
  M.onto x x _ (dom_one _) (cod_one _)

theorem acts (k : Binary A) (r : M.Detects R) (x : U.X a) (s : Cells.Hom L x x) :
    Acts L i hi R s ↔ M.UnitAt x s := by
  constructor
  · intro w
    obtain ⟨t,e⟩ := M.find x
    have l := (r _ _ _).mp (w.1 _ t)
    have j := k.right (M.triangles s t) (e.trans (.of_eq (congrArg (one X).app (M.target s).symm)))
    exact j.symm.trans (l.trans e)
  intro w
  constructor
  · intro y t
    exact (r _ _ _).mpr (k.left (M.triangles s t)
      (w.trans (.of_eq (congrArg (one X).app (M.source t).symm))))
  intro y t
  exact (r _ _ _).mpr (k.right (M.triangles t s)
    (w.trans (.of_eq (congrArg (one X).app (M.target t).symm))))

theorem units (k : Binary A) (r : M.Detects R) : HasUnits L i hi R := by
  intro a x
  obtain ⟨s,v⟩ := M.find x
  exact ⟨s,(M.acts k r x s).mpr v⟩

end Comparison
end
end Outer

end Positive
end WeakUnits.Theta
