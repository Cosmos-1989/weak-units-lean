module
public import WeakUnits.ExtractedCategory

@[expose] public section

/-! # Strict arrows are exactly strict enriched functors preserving all weak units -/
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
def forget (F : ModelFor.Enriched.Functor r s) : Functor (category r) (category s) where
  obj := F.obj
  arr := F.arr
  mult := by
    intro M x y z p q
    exact (congrArg (fun k => k.seq (F.arr x z)) (on_pairs r (width n) p q)).trans
      ((F.mult p q).trans (on_pairs s (width n) _ _).symm)
  unit x := (unit_condition r s (F.arr x x)).mpr (F.unit x)

def remember (F : Functor (category r) (category s)) : ModelFor.Enriched.Functor r s where
  obj := F.obj
  arr := F.arr
  mult := by
    intro M x y z p q
    refine (congrArg (fun k => k.seq (F.arr x z)) (on_pairs r (width n) p q).symm).trans ?_
    exact (F.mult (x := x) (y := y) (z := z) p q).trans
      (on_pairs s (width n) (x := F.obj x) (y := F.obj y) (z := F.obj z) _ _)
  unit x := (unit_condition r s (x := x) (l := F.obj x) (F.arr x x)).mp (F.unit x)

def extract (p : Arrow (root r) (root s)) := forget r s (ModelFor.Enriched.restrict r s p)

def assembleMap (F : Functor (category r) (category s)) := ModelFor.Enriched.lift (remember r s F)

theorem extract_assemble (F : Functor (category r) (category s)) :
    extract r s (assembleMap r s F) = F :=
  congrArg (forget r s) (ModelFor.Enriched.restrict_lift r s (remember r s F))

theorem assemble_extract (p : Arrow (root r) (root s)) :
    assembleMap r s (extract r s p) = p :=
  ModelFor.Enriched.lift_restrict r s p

theorem injective {p q : Arrow (root r) (root s)} (e : extract r s p = extract r s q) :
    p = q :=
  (assemble_extract r s p).symm.trans ((congrArg (assembleMap r s) e).trans
    (assemble_extract r s q))

end
end WeakUnits.Cells.Native.Enrichment.Extraction
