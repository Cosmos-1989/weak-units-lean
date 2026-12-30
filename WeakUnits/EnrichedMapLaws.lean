module
public import WeakUnits.EnrichedActionLaws

@[expose] public section

/-! # Extraction and assembly respect the strict category laws -/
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
open ModelFor.Enriched (lower decoded read_lift outer)
open Tower (Strict)
theorem assemble_id : assembleMap r r (Functor.id (category r)) = Globular.Arrow.id (root r) := by
  apply Globular.Arrow.ext
  unfold assembleMap
  rw [read_lift,Globular.Arrow.read_id]
  exact congrArg (fun k => Strict.step (h := h) (Step.ident A) k) (lower_id r)

theorem assemble_seq (F : Functor (category r) (category s)) (G : Functor (category s) (category u)) :
    assembleMap r u (F.seq G) = (assembleMap r s F).seq (assembleMap s u G) := by
  apply Globular.Arrow.ext
  unfold assembleMap
  rw [Globular.Arrow.read_seq,read_lift,read_lift,read_lift]
  exact congrArg (fun k => Strict.step (h := h) (outer (remember r u (F.seq G))) k)
    (lower_seq r s u F G)

theorem extract_id : extract r r (Globular.Arrow.id (root r)) = Functor.id (category r) := by
  rw [← assemble_id,extract_assemble]

theorem extract_seq (p : Arrow (root r) (root s)) (q : Arrow (root s) (root u)) :
    extract r u (p.seq q) = (extract r s p).seq (extract s u q) := by
  have e := assemble_seq r s u (extract r s p) (extract s u q)
  rw [assemble_extract,assemble_extract] at e
  exact (congrArg (extract r u) e.symm).trans (extract_assemble r u _)

end
end WeakUnits.Cells.Native.Enrichment.Extraction
