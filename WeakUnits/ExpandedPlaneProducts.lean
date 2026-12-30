module
public import WeakUnits.PlanarTriangleTests
public import WeakUnits.InternalDiscreteLetters

@[expose] public section

/-! # The enlarged plane preserves and reflects both lower compositions -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad Rewriting.Computad.Occurrences
open Interval.Enriched.Boundary (Based)
open Interval.Stack (Label)
open Rewriting.Strict3 (Sheet)
noncomputable section
variable (P : Internal.Computad)

open Theta.Strings Theta.Collapse.Wreath
open Rewriting (Axis)
variable {a b c : (cells 3 3).obj P.T}

variable (p q r : P.C.barPlane.Globe₂)

theorem bar_row :
    axis₀ 2 P.T (P.expand p).val (P.expand q).val (P.expand r).val ↔
      Triangle (C := theta 1) P.C.barPlane.nerve₂ inner₁ p q r := by
  rw [P.row_iff,across_iff]
  rw [(P.expand_spec p).1,(P.expand_spec q).1,(P.expand_spec r).1,
    (P.expand_spec p).2.2,(P.expand_spec q).2.1,(P.expand_spec r).2.1,(P.expand_spec p).2.1]
  refine and_congr_right fun m => ?_
  have w := decode_across (C := P.C) (p := p) (q := q) m
  constructor
  · rintro ⟨s,t⟩
    have e : decodeBar (P.C.barPlane.across p q) = decodeBar r :=
      AntichainCell.ext (w.1.trans s.symm) (w.2.2.trans t)
    exact (encode_decode _).symm.trans ((congrArg encodeBar e).trans (encode_decode _))
  rintro rfl
  exact ⟨w.1,w.2.2.symm⟩

theorem bar_column :
    axis₁ 1 P.T (P.expand p).val (P.expand q).val (P.expand r).val ↔
      Triangle (C := base) (homs (C := theta 1) P.C.barPlane.nerve₂) () p q r := by
  rw [P.column_iff,along_iff]
  rw [(P.expand_spec p).1,(P.expand_spec q).1,(P.expand_spec r).1,
    (P.expand_spec p).2.1,(P.expand_spec q).2.1,(P.expand_spec r).2.1]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨s,f,t⟩
    have k := (bar_match (C := P.C) p q).mpr f
    have w := decode_along (C := P.C) (p := p) (q := q) k
    have e : decodeBar (P.C.barPlane.along p q k) = decodeBar r :=
      AntichainCell.ext (w.1.trans s.symm) (w.2.2.trans t)
    exact ⟨k,(encode_decode _).symm.trans ((congrArg encodeBar e).trans (encode_decode _))⟩
  rintro ⟨k,rfl⟩
  have w := decode_along (C := P.C) (p := p) (q := q) k
  exact ⟨w.1,(bar_match (C := P.C) p q).mp k,w.2.2.symm⟩

theorem bar_vertices (e f : Bool) :
    vertexSide P.T e (P.expand p).val = vertexSide P.T f (P.expand q).val ↔
      (if e then p.dst else p.src) = (if f then q.dst else q.src) := by
  rw [P.vertices,Rewriting.Computad.endpoint,Rewriting.Computad.endpoint,(P.expand_spec p).2.2,(P.expand_spec q).2.2,
    (P.expand_spec p).2.1,(P.expand_spec q).2.1]
  exact Iff.rfl

theorem bar_meeting :
    pathSide P.T true (P.expand p).val = pathSide P.T false (P.expand q).val ↔
      p.src = q.src ∧ p.principal.val.dst = q.principal.val.src := by
  rw [P.path_eq,(P.expand_spec p).2.1,(P.expand_spec q).2.1]
  refine and_congr_right fun _ => ?_
  change Axis.vertical.Fits (P.top (P.expand p).val).val.src
    (P.top (P.expand q).val).val.src ↔ _
  rw [(P.expand_spec p).1,(P.expand_spec q).1]
  exact (bar_match (C := P.C) p q).symm

end
end WeakUnits.StrictTower.Globes.Internal.Computad
