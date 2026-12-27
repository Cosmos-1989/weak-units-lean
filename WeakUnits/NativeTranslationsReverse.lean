module
public import WeakUnits.NativeOperationUnits

@[expose] public section

/-! # Recovering invertible translations from the hom comparisons -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b : B}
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
variable {g l m : Nat} {r t : (theta n).Obj}
  {x y z : A.X a}

open Rect.Prolong.Tables (ProductCompatible)
open Assembly (stable)
variable {U : FamilyOf (n := n+1) (extend h N)} {k : ProductCompatible (down U)}

open Rect.Prolong.Tables.MarkedTable (triple across mid)
open Rect.Prolong.Tables (oneLink)
open Outer.Action (pairs project inputs fromLeft fromRight multiply Witness)
variable (U) (w : Closed h (down U) a)

open Outer.Action (Computes)
open Pasting (HEquiv Homotopic)

open Outer.Action (leftBase leftOutput rightBase rightOutput left right keep)
open Pasting.Translation (hold through flip exchange)
open Pasting.Coordinates (joint)
open Rect.Prolong.Tables.MarkedTable (liftUnit)
variable {U} (c : Correct U) (p : Cells.Hom (atoms N) x x) (s : IsIdentity U a x p)

abbrev liftEntry (U : FamilyOf (n := n+1) (extend h N)) (p : Cells.Hom (atoms N) x x)
    (t : (theta n).Obj) :=
  liftUnit (q := pairAt A a) (A := down U) (x := x) t (entry (down U) p)

theorem fixed_entry (t : (theta n).Obj) :
    ((inclusion U (bd x x)).val t).app (liftEntry U p t) =
      ((realizedRoom U (bd x x)).act ((theta n).last t)).app (fixedVertex U p) :=
  ((inclusion U (bd x x)).natural ((theta n).last t) (entry (down U) p)).trans
    (congrArg ((realizedRoom U (bd x x)).act ((theta n).last t)).app
      (Labels.computes U (b := bd x x) p))

variable (k : ProductCompatible (down U))
include c s

theorem left_equiv (y : A.X a) (t : (theta n).Obj) :
    HEquiv ((table h w).left k (x := x) (entry (down U) p) y t) := by
  obtain ⟨m,g⟩ := operation U x x y
  refine through ((table h w).binary k x x y t) _ ((inclusion U (bd x x)).val t)
    ((inclusion U (bd x y)).val t) (c _ t) (m.val t) (liftEntry U p t)
    (computes_at U w x x y g t) ?_
  rw [fixed_entry]
  exact operates_left c p s y g t

theorem right_equiv (y : A.X a) (t : (theta n).Obj) :
    HEquiv ((table h w).right k (x := x) (entry (down U) p) y t) := by
  obtain ⟨m,g⟩ := operation U y x x
  refine through (flip ((table h w).binary k y x x t)) _ ((inclusion U (bd x x)).val t)
    ((inclusion U (bd y x)).val t) (c _ t) ((exchange _ _).to.thenMap (m.val t)) (liftEntry U p t)
    (computes_at U w y x x g t) ?_
  rw [fixed_entry]
  exact operates_right c p s y g t

theorem weak_of_acts : Weak h w k p :=
  ⟨(computes h w k p p).trans (s.1 x p),left_equiv w c p s k,right_equiv w c p s k⟩

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
