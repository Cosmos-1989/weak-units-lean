module
public import WeakUnits.NativeOutput

@[expose] public section

/-! # The realized binary span computes strict composition on every pair of cells -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}
    {h : d < directions} {T : Pre (theta (n+1))} {e : A.Ends}
    {R H : (theta n).Obj} {k : Nat}

namespace Arrays
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags)
open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
open Row (ord)
variable {g l m : Nat} {r s t : (theta n).Obj}
  {x y z : A.X a}

variable (h : d < directions)

variable {D : FamilyOf N} (w : Closed h D a)

open Rect.Prolong.Tables.MarkedTable (across)
open Rect.Prolong.Tables (oneLink ProductCompatible)

abbrev binary (p : Cells.Hom (N.atShape t) x y) (q : Cells.Hom (N.atShape t) y z) :
    Content N (MarkedTable.triple x y z) t := (String.bin (N := N) p q).cell

theorem read_bin (p : Cells.Hom (N.atShape t) x y) (q : Cells.Hom (N.atShape t) y z) :
    reduce h across _ ((site n).unit t) (MarkedTable.triple x y z) (binary (N := N) p q) 0 =
      Cells.times (N.atShape t) ⟨d,h⟩ rfl p q := by
  refine ((String.bin (N := N) p q).snoc h (l := 0) (u := 1) (by decide)
    (by change _ ≤ 2; decide)
    (String.picked (Strings.leg t .out) (Family.Mark.positive_leg (site n) _ _) (0 : Fin 1))).trans ?_
  rw [String.singleton]
  change Cells.times (N.atShape t) ⟨d,h⟩ rfl
    ((N.pull _ ((site n).unit t)).val _ p) ((N.pull _ ((site n).unit t)).val _ q) = _
  rw [N.unit,N.unit]

def binAt (p : Cells.Hom (atoms N) x y) (q : Cells.Hom (atoms N) y z) :
    ((MarkedTable.mid D (pairAt A a) x y z).obj (theta n).pt).obj 0 :=
  ((insert (tag D (MarkedTable.triple x y z))).val _).app (m := 0) (binary (N := N) p q)

theorem read_side (s : Names (A.X a) 2) (v : Content N s (theta n).pt) (i : Face 1 2) :
    (((table h w).side s i).val (theta n).pt).app
      (((insert (tag D s)).val _).app (m := 0) v) =
        entry D (a := bd (sub s i 0) (sub s i 1)) (reduce h i _ ((site n).unit (theta n).pt) s v 0) := by
  let c := (table h w).cut i s
  let o := oneLink D (pairAt A a) (sub s i)
  have b := Realization.natural (c.seq o)
  rw [Realization.send_comp] at b
  have k := congrArg (fun f => (Mor.val f (theta n).pt).app (m := 0) v) b
  exact k

theorem incoming (p : Cells.Hom (atoms N) x y) (q : Cells.Hom (atoms N) y z) :
    (((table h w).fst x y z).val (theta n).pt).app (binAt (D := D) p q) = entry D p ∧
    (((table h w).snd x y z).val (theta n).pt).app (binAt (D := D) p q) = entry D q := by
  let s := MarkedTable.triple x y z
  let v := binary (N := N) (t := (theta n).pt) p q
  exact ⟨(read_side h w s v (unitStep (0 : Fin 2))).trans
      (congrArg (entry D) (take_single h s (0 : Fin 2) v)),
    (read_side h w s v (unitStep (1 : Fin 2))).trans
      (congrArg (entry D) (take_single h s (1 : Fin 2) v))⟩

theorem outgoing (p : Cells.Hom (atoms N) x y) (q : Cells.Hom (atoms N) y z) :
    (((table h w).out x y z).val (theta n).pt).app (binAt (D := D) p q) =
      entry D (Cells.times (atoms N) ⟨d,h⟩ rfl p q) :=
  (read_side h w (MarkedTable.triple x y z) (binary (N := N) p q) across).trans
    (congrArg (entry D) (read_bin h (N := N) p q))

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
