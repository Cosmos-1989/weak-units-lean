module
public import WeakUnits.NativeRowMarks

@[expose] public section

/-! # The marked table associated to a strict nonunital nerve -/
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

theorem take_single (s : Names (A.X a) m) (j : Fin m) (v : Content N s t) :
    reduce h (unitStep j) _ ((site n).unit t) s v (0 : Fin 1) = v j :=
  ((pack s v).singleton h (l := j.val) (x := t) j.isLt
    (String.picked _ (admissible (unitStep j) ((site n).unit t)) (0 : Fin 1))).trans
      (N.unit (v j))

def table : MarkedTable D (pairAt A a) where
  cut u s := cut h w u s
  ident s := Marking.Hom.ext (part_unit h s)
  comp u v s := Marking.Hom.ext (part_comp h u v s)
  single s j := Marking.Hom.ext (Mor.ext fun t _ v => take_single h s j (N := N) (t := t) v)

def writeAt (s : Names (A.X a) m) (t : (theta n).Obj) :=
  (MarkedTable.place D (pairAt A a) m s).val t

def label (r : String N a (block m t)) (k : Nat) :
    ((table h w).table.rows.obj (m,t)).obj k :=
  ⟨names r,(writeAt (D := D) (names r) t).app (m := k) r.cell⟩

theorem labelling (s : Names (A.X a) m) (v : Content N s t) (u : Face l m)
    (f : (theta n).hom r t) (p : (site n).has f) (k : Nat) :
    label h w ((pack s v).along h (uniform u.val f) (admissible u p)) k =
      (Rect.Prolong.act (table h w).table.rows u.val u.property f).app (label h w (pack s v) k) := by
  apply congrArg (Sigma.mk (sub s u))
  let o := MarkedTable.place D (pairAt A a) l (sub s u)
  let d := (part (N := N) h u s).val t
  have e := congrArg (fun q => (Mor.val q t).app (m := k) v)
    ((table h w).transport u s)
  exact (congrArg ((o.val r).app (m := k)) (factor h u s f p v).symm).trans
    ((o.natural f p (n := k) (d.app (m := k) v)).trans
      (congrArg ((MarkedTable.space D (pairAt A a) l (sub s u)).act f).app e.symm))

def rowMap : Rows.ArrowData ((extend h N).space a) (table h w).table.rows where
  val x := ⟨fun {k} v => label h w (m := x.1) (t := x.2) v k,fun u r =>
    congrArg (Sigma.mk (names (N := N) (a := a) (l := x.1) (t := x.2) r))
      ((writeAt (D := D) (names (N := N) (a := a) (l := x.1) (t := x.2) r) x.2).natural u r.cell)⟩
  natural := by
    rintro ⟨l,r⟩ ⟨m,t⟩ k ⟨f,g⟩ ⟨u,p⟩ v
    exact labelling h w (names v) v.cell ⟨f,u⟩ g p k

def objMap (N : System A.next (site n)) (a : B) :
    Pasting.Map (((extend h N).space a).obj (pt (theta n))) (Pasting.discrete (A.X a)) :=
  ⟨fun v => v.node 0 (Nat.le_refl 0),fun _ _ => rfl⟩

theorem aligned : Rows.Aligned (table h w).objects (rowMap h w) (objMap h N a) :=
  fun _ _ => rfl

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
