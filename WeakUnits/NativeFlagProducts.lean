module
public import WeakUnits.NativeIdentityLabels

@[expose] public section

/-! # Preservation of deeper markings by lower and top compositions -/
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
    {R H : (theta n).Obj}

namespace Arrays
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags)
open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
open Row (ord)
variable {g l m : Nat} {r s t : (theta n).Obj}
  {x y z : A.X a}

open Rect.Prolong.Tables (ProductCompatible)
open Assembly (stable)
variable {U : FamilyOf (n := n+1) (extend h N)} {k : ProductCompatible (down U)}

open Native.String (bead bead_mul as_bead)
open Disks (globes)

def ProductMarks {M : System S (site n)} (F : FamilyOf M) :=
  ∀ {i a b c} (p : S.P i a b c) (j : Fin n)
    (u : (M.atShape ((globes n).upper j)).X a) (v : (M.atShape ((globes n).upper j)).X b),
      (F a).has j u → (F b).has j v → (F c).has j ((M.atShape _).op p u v)

theorem empty_products {M : System S (site 0)} (D : FamilyOf M) : ProductMarks D :=
  fun _ j => Fin.elim0 j

theorem high_marks (w : ProductMarks (down U)) (a) : Closed h (down U) a :=
  fun j {_ _ _} => w (high h _ _ _) j

theorem low_marks {r s : A.X a} {t u : A.X b} (p : S.P i a b c) (j : Fin n)
    (v : (N.atShape ((globes n).upper j)).X (bd r s))
    (w : (N.atShape ((globes n).upper j)).X (bd t u)) :
    (down U (bd (A.op p r t) (A.op p s u))).has j ((N.atShape _).op (low p r s t u) v w) ↔
      (U c).has j.succ (String.mul p (bead (N := N) v) (bead (N := N) w)) :=
  iff_of_eq (congrArg ((U c).has j.succ) (bead_mul p (N := N) v w).symm)

theorem down_products (w : ProductMarks U) (g : ∀ a, Closed h (down U) a) :
    ProductMarks (down U) := by
  intro i a b c p j u v l r
  cases p with
  | low p x x' y y' => exact (low_marks p j u v).mpr (w p j.succ _ _ l r)
  | top m x y z =>
    obtain rfl : i = ⟨d,h⟩ := Fin.ext m
    exact g _ j u v l r

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
