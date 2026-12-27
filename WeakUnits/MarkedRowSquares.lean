module
public import WeakUnits.MarkedRowMap

@[expose] public section

/-! # All three sides of realized composition commute with strict maps -/
namespace WeakUnits.Cells.Native.Labels.Arrays
open Theta Theta.Site Theta.Positive Theta.Strings
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags oneLink)
open Unital.Extension.Pin (unitStep)
open Realization (insert realize send Pointwise)
open Pasting (HEquiv)
noncomputable section
variable {B C : Type} {n d l k : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {a : B} {A : Layer S} {A' : Layer T}
    {N : System A.next (site n)} {N' : System A'.next (site n)}
    {h : d < 4} {p : Step f A A'} {m : Map p.next N N'} {x y z : A.X a}
    {D : FamilyOf N} {D' : FamilyOf N'} (e : Preserves m D D')
    {t : (theta n).Obj}
namespace ChangeRows

variable (w : Closed h D a) (w' : Closed h D' (f.map a))

theorem exchange {P Q S T : Space (site n)}
    {A : Marking (Disks.globes n) P} {B : Marking (Disks.globes n) Q}
    {C : Marking (Disks.globes n) S} {D : Marking (Disks.globes n) T}
    {r : Marking.Hom A B} {s : Marking.Hom A C} {u : Marking.Hom B D}
    {v : Marking.Hom C D} (a : r.seq u = s.seq v) :
    (send r).thenMap (send u) = (send s).thenMap (send v) :=
  (Realization.send_comp r u).symm.trans
    ((congrArg send a).trans (Realization.send_comp s v))

theorem combine {P Q R S T V : Pre (theta n)} {a : Transform P Q} {b : Transform Q R}
    {c : Transform S T} {d : Transform T V} {x : Transform P S} {y : Transform Q T}
    {z : Transform R V} (l : a.thenMap y = x.thenMap c) (r : b.thenMap z = y.thenMap d) :
    (a.thenMap b).thenMap z = x.thenMap (c.thenMap d) := by
  apply Transform.ext
  intro t k s
  exact (congrArg (fun i => (Transform.val i t).app ((a.val t).app s)) r).trans
    (congrArg (d.val t).app (congrArg (fun i => (Transform.val i t).app s) l))

theorem square (s : Names (A.X a) 2) (u : Face 1 2) :
    ((table h w).side s u).thenMap (send (arrowAt e (bd (sub s u 0) (sub s u 1)))) =
      (send (map e s)).thenMap ((table h w').side (names p s) u) :=
  combine (exchange (cut_map e w w' s u)) (exchange (one_map e (sub s u)))

abbrev component (x y : A.X a) (t : (theta n).Obj) := (send (arrowAt e (bd x y))).val t

theorem on_entry {b : A.Ends} (v : (atoms N).X b) :
    ((send (arrowAt e b)).val (theta n).pt).app (entry D v) =
      entry D' ((m.atShape (theta n).pt).val b v) :=
  congrArg (fun r : Mor (N.space b) (restrict (site n) (realize (D' (p.next.map b)))) =>
    (r.val (theta n).pt).app (m := 0) v) (Realization.natural (arrowAt e b))

theorem on_unit (v : Cells.Hom (atoms N) x x) (t : (theta n).Obj) :
    (component e x x t).app (MarkedTable.liftUnit (q := pairAt A a) (A := D) (x := x) t (entry D v)) =
      MarkedTable.liftUnit (q := pairAt A' (f.map a)) (A := D') (x := p.val _ x) t
        (entry D' ((m.atShape (theta n).pt).val _ v)) :=
  ((send (arrowAt e (bd x x))).natural ((theta n).last t) (entry D v)).trans
    (congrArg ((realize (D' _)).act ((theta n).last t)).app (on_entry e v))

theorem reflects (g : EquivAll e) {b : A.Ends} (v u : (atoms N).X b)
    (k : ClassOf D' _ ((m.atShape (theta n).pt).val _ v) ((m.atShape (theta n).pt).val _ u)) :
    ClassOf D b v u := by
  apply (g b (theta n).pt).one
  rw [on_entry e v,on_entry e u]
  exact k

end ChangeRows
end
end WeakUnits.Cells.Native.Labels.Arrays
