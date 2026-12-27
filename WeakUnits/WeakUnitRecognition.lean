module
public import WeakUnits.WeakUnitClasses

@[expose] public section

/-! # Weak units are precisely the representatives of the identity class -/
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

variable (h : d < directions)

variable {D : FamilyOf N} (w : Closed h D a)

open Rect.Prolong.Tables (ProductCompatible)
open Pasting.Translation (value evaluation on_equal on_equal')
variable (k : ProductCompatible D)

open Pasting.Translation (evaluate hold_path paired)


theorem change_unit {p p' : Cells.Hom (atoms N) x x}
    (c : ClassOf D _ p p') (s : Weak h w k p) : Weak h w k p' := by
  have v (t : (theta n).Obj) :
      ((realize (D (bd x x))).obj t).cls (MarkedTable.liftUnit (A := D) (q := pairAt A a)
        (x := x) t (entry D p)) =
      ((realize (D (bd x x))).obj t).cls (MarkedTable.liftUnit (A := D) (q := pairAt A a)
        (x := x) t (entry D p')) :=
    congrArg ((realize (D (bd x x))).act ((theta n).last t)).components c
  constructor
  · have b := (acts h w k s).1 x p'
    exact (computes h w k p' p').trans (Eq.trans (Eq.symm (eq_left h w k p' c)) b)
  · intro y t
    let g := (table h w).binary k x x y t
    exact Pasting.HEquiv.transport
      (((paired (hold_path _ (v t)) (Pasting.identity _)).post g.choose).post
        (((table h w).out x x y).val t)) (s.left y t)
  · intro y t
    let g := Pasting.Translation.flip ((table h w).binary k y x x t)
    exact Pasting.HEquiv.transport
      (((paired (hold_path _ (v t)) (Pasting.identity _)).post g.choose).post
        (((table h w).out y x x).val t)) (s.right y t)

theorem unique {p p' : Cells.Hom (atoms N) x x} (s : Weak h w k p)
    (c : Acts (atoms N) ⟨d,h⟩ rfl (ClassOf D) p') : ClassOf D _ p' p :=
  Eq.trans (Eq.symm ((acts h w k s).1 x p')) (c.2 x p)

theorem weak_iff {p : Cells.Hom (atoms N) x x} (s : Weak h w k p)
    (p' : Cells.Hom (atoms N) x x) :
    Weak h w k p' ↔ Acts (atoms N) ⟨d,h⟩ rfl (ClassOf D) p' :=
  ⟨acts h w k,fun c => change_unit h w k (Eq.symm (unique h w k s c)) s⟩

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
