module
public import WeakUnits.EnrichmentFunctors

@[expose] public section

/-! # The strict enrichment at the object layer and the action of a hom map -/
namespace WeakUnits.Cells.Native.Enrichment.Extraction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open ModelFor.RowProduct (width)
open ModelFor.Horizontal (root)
open ModelFor.Enriched (readHom)
open ModelFor.Endpoints (presentation)
open Shift.Homs (on_pairs H)
variable {A : Layer (initial (n+1))} {W : Tower (n+1) A.next n} {h : 0 < n+1}
    (r : (Tower.step h A W).Recursive)
    {B : Layer (initial (n+1))} {V : Tower (n+1) B.next n}
    (s : (Tower.step h B V).Recursive)
    {L : Layer (initial (n+1))} {Z : Tower (n+1) L.next n}
    (u : (Tower.step h L Z).Recursive)
    {x y z : A.X PUnit.unit} {l m : B.X PUnit.unit} {t : (theta n).Obj}
abbrev fib := ModelFor.Endpoints.hom r

def category : Category n :=
  ⟨A.X .unit, fib r, structureAt r (width n) .unit, unital r (width n) .unit⟩

theorem read_app (p : Arrow (fib r x y) (fib s l m)) (v : (W.system.atShape t).X (bd x y)) :
    ((readHom r s x y l m p).map.val t).app (m := 0) v =
      encode s (width n) (app p (decode r (width n) v)) := rfl

theorem read_action (p : Arrow (fib r x y) (fib s l m)) (v : At (fib r x y) t) :
    ((readHom r s x y l m p).map.val t).app (m := 0) (encode r (width n) v) =
      encode s (width n) (app p v) := by
  rw [read_app,decode_encode]

theorem unit_condition (p : Arrow (fib r x x) (fib s l l)) :
    (∀ v : Vertex (fib r x x), Weak (category r).op (x := x) v →
        Weak (category s).op (x := l) (app p v)) ↔
    ∀ v : Cells.Hom (Labels.atoms W.system) x x, Tower.UnitAt r v →
      Tower.UnitAt s (x := l) (((readHom r s x x l l p).map.val (theta n).pt).app (m := 0) v) := by
  constructor
  · intro k v e
    rw [read_app]
    exact (weak_iff s (width n) _).mp (k _ ((unit_iff r (width n) v).mp e))
  intro k v e
  have g := k _ ((weak_iff r (width n) v).mp e)
  rw [read_action] at g
  exact (weak_iff s (width n) _).mpr g

end
end WeakUnits.Cells.Native.Enrichment.Extraction
