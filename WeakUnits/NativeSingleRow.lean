module
public import WeakUnits.NativeMarkedTable

@[expose] public section

/-! # Evaluation of the marked row map on all suspended shapes -/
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

open Rect.Prolong.Tables (diagonal Table)

theorem bead_eq (v : (N.atShape t).X (bd x y)) (k : Nat) :
    String.bead (N := N) v = pack (Table.two x y)
      (((diagonal D (pairAt A a) (Table.two x y)).map.val t).app (m := k) v) := by
  apply String.ext
  · intro b u
    cases b <;> rfl
  · intro j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

theorem bead_value (v : (N.atShape t).X (bd x y)) (k : Nat) :
    ((rowMap h w).val (1,t)).app (m := k) (String.bead (N := N) v) =
      ((table h w).pin x y t).app (((insert (D (bd x y))).val t).app (m := k) v) := by
  let s := Table.two x y
  erw [bead_eq (D := D) v k]
  apply congrArg (Sigma.mk s)
  exact congrArg (fun p => (Mor.val p t).app (m := k) v)
    (Realization.natural (diagonal D (pairAt A a) s)).symm

variable (k : Rect.Prolong.Tables.ProductCompatible D)

abbrev Chosen (D : FamilyOf N) (a : B) :=
  ∀ x : A.X a, ((realize (D (bd x x))).obj (theta n).pt).obj 0

def Admissible (u : Chosen D a) : Prop :=
  ∀ x, (table h w).Weak k x (u x)

abbrev Output (u : Chosen D a) :=
  (table h w).Output u (rowMap h w) (objMap h N a)

def build (u : Chosen D a) (z : Admissible h w k u) : Output h w u :=
  (table h w).output k u (rowMap h w) (objMap h N a) z (aligned h w)

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
