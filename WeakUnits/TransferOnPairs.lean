module
public import WeakUnits.LabelRelations
public import WeakUnits.CoverIdentityActions
public import WeakUnits.LiftJoints

@[expose] public section

/-! # Transport by simultaneous lifting of parallel pairs -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}
variable {J : Category.{0,0}} {a : J.Obj} {R : Target J (siteCat 4)} {B : Sides R}
    {D : J.Obj → Four.{0}} {F : StrictAction D} {P : Span B F}
    {n : Nat} {L : CellLevel n} {T : Target J (siteCat (n+1))}

namespace LowerPath
variable (h : LowerPath L P T) (r : L.HasRims)
    (k : InjectiveFibrant (T.obj a)) (c : h.CoversAt)

theorem joins (w : L.wall (D a)) (s : h.Generator a w) :
    Joins (boundaryMap (T.obj a)) (h.rim r w) (h.value w 0 (s.cell 0)) (h.value w 1 (s.cell 1)) :=
  (h.graph r w s).property

include k c r in
/-- It suffices to compare the recursive relations on paired generators.
Every cell on the first side occurs in such a pair, and two lifts
of parallel cells can use the same path on the entire rim. -/
theorem transfer
    (onto : Function.Surjective (fun w : L.wall (D a) => wall P L w 0))
    (X : Cells.Parallel (L.layer (B.obj 0 a))) (Y : Cells.Parallel (L.layer (B.obj 1 a)))
    (s : ∀ w (u v : h.Generator a w), X _ (u.cell 0) (v.cell 0) ↔ Y _ (u.cell 1) (v.cell 1))
    (d : ∀ w x y, Y w x y ↔ L.linked (T.obj a) ((h.label 1).val a) w x y) :
    ∀ w x y, X w x y ↔ L.linked (T.obj a) ((h.label 0).val a) w x y := by
  intro w
  obtain ⟨t,rfl⟩ := onto w
  intro x y
  obtain ⟨u,rfl⟩ := h.hits r t k c 0 x
  obtain ⟨v,rfl⟩ := h.hits r t k c 0 y
  exact (s t u v).trans ((d _ _ _).trans
    (Joins.transport (evaluate_fib k _) (h.joins r t u) (h.joins r t v)).symm)

end LowerPath

namespace CoversAll
variable {M N : Four.{0}} {f : StrictMap M N} (q : CoversAll f)
include q

theorem detects₀ (x y : M.O) : StrictMap.rel0 M x y ↔ StrictMap.rel0 N (f.obj x) (f.obj y) :=
  FaceMap.Cover.descend 0 rfl q.vertices q.p q.detects₁ PUnit.unit x y

theorem wall₁ : Function.Surjective (onObjects f.obj).next.map :=
  q.vertices.onto_next (fun w => ⟨w,rfl⟩)

theorem wall₂ : Function.Surjective f.one.next.map := q.p.onto_next q.wall₁

theorem wall₃ : Function.Surjective f.two.next.map := q.q.onto_next q.wall₂

theorem wall₄ : Function.Surjective f.three.next.map := q.r.onto_next q.wall₃

end CoversAll

end
end WeakUnits.Theta.Indexed
