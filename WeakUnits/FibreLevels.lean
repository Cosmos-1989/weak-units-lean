module
public import WeakUnits.IteratedTruncation

@[expose] public section

/-! # Invariance of all fibre truncation levels under changes of both total space and base -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

open Arc (fibre atEnd)

open PathObject
variable {A B : Simp}

theorem Level.move (t : KanFibration p) (w : Y.obj 1) (i j : Fin 2)
    (v : Level n (fibre p (atEnd w i)).toSimp) :
    Level n (fibre p (atEnd w j)).toSimp := by
  have l : TrivialFibration (evaluationOver p (walk w) i) := moves t _ _
  have r : TrivialFibration (evaluationOver p (walk w) j) := moves t _ _
  exact (Level.iff (KanFibration.domain l.kan (Over.kan p t _)) (Over.kan p t _)
    (.of_trivial r)).mp (Level.of_trivial l (Over.kan p t _) v)

theorem Level.along (t : KanFibration p) {x y : Y.obj 0} (e : Y.cls x = Y.cls y) :
    Level n (fibre p x).toSimp ↔ Level n (fibre p y).toSimp := by
  have r : Components.Path Y.edges x y := Quotient.exact e
  clear e
  induction r with
  | step s =>
    obtain ⟨w,rfl,rfl⟩ := s
    exact ⟨Level.move t w 0 1,Level.move t w 1 0⟩
  | rev _ ih => exact ih.symm
  | concat _ _ ih jh => exact ih.trans jh

theorem Level.transfer {a : Map X A} {b : Map Y B} {f : Map X Y} {g : Map A B}
    (h : ∀ {m} (z : X.obj m), b.app (f.app z) = g.app (a.app z))
    (l : KanFibration a) (t : KanFibration b) (u : KanObject A) (v : KanObject B)
    (e : HEquiv f) (d : HEquiv g)
    (w : ∀ x, Level n (fibre a x).toSimp) (y : B.obj 0) : Level n (fibre b y).toSimp := by
  obtain ⟨x,j⟩ := d.onto y
  apply (Level.along t j).mp
  exact (Level.iff (Over.kan a l x) (Over.kan b t _)
    (Over.equiv a b h (x := x) rfl l t u v e d)).mp (w _)

end WeakUnits.Pasting.Fillers
