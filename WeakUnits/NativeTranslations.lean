module
public import WeakUnits.NativeTableProduct
public import WeakUnits.TranslationsOnClasses

@[expose] public section

/-! # Strict cells, induced translations and multiplication on components -/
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

open Rect.Prolong.Tables (ProductCompatible)
open Pasting.Translation (value evaluation on_equal on_equal')
variable (k : ProductCompatible D)

abbrev mul (p : Cells.Hom (atoms N) x y) (q : Cells.Hom (atoms N) y z) :=
  Cells.times (atoms N) ⟨d,h⟩ rfl p q

abbrev side (D : FamilyOf N) (x y : A.X a) := (realize (D (bd x y))).obj (theta n).pt

theorem computes (p : Cells.Hom (atoms N) x y) (q : Cells.Hom (atoms N) y z) :
    (side D x z).cls (((table h w).product k x y z (theta n).pt).app (entry D p,entry D q)) =
      (side D x z).cls (entry D (mul h p q)) := by
  obtain ⟨b,c⟩ := incoming h w p q
  exact (Pasting.Translation.value ((table h w).binary k x y z (theta n).pt)
    (((table h w).out x y z).val (theta n).pt) _ _ _ b c).trans
      (congrArg (side D x z).cls (outgoing h w p q))

theorem fixed_pt (p : (side D x x).obj 0) :
    MarkedTable.liftUnit (x := x) (A := D) (q := pairAt A a) (theta n).pt p = p := by
  unfold MarkedTable.liftUnit
  rw [← (theta n).unique ((theta n).unit _)]
  exact (realize (D _)).ident p

theorem left_value (p : Cells.Hom (atoms N) x x) (q : Cells.Hom (atoms N) x y) :
    (side D x y).cls (((table h w).left k (x := x) (entry D p) y (theta n).pt).app (entry D q)) =
      (side D x y).cls (entry D (mul h p q)) := by
  obtain ⟨b,c⟩ := incoming h w p q
  exact (evaluation ((table h w).binary k x x y (theta n).pt)
    (((table h w).out x x y).val (theta n).pt) _ _ _
    (b.trans (fixed_pt (D := D) (x := x) _).symm) c).trans
      (congrArg (side D x y).cls (outgoing h w p q))

theorem right_value (p : Cells.Hom (atoms N) x y) (q : Cells.Hom (atoms N) y y) :
    (side D x y).cls (((table h w).right k (x := y) (entry D q) x (theta n).pt).app (entry D p)) =
      (side D x y).cls (entry D (mul h p q)) := by
  obtain ⟨b,c⟩ := incoming h w p q
  exact (evaluation (Pasting.Translation.flip ((table h w).binary k x y y (theta n).pt))
    (((table h w).out x y y).val (theta n).pt) _ _ _
    (c.trans (fixed_pt (D := D) (x := y) _).symm) b).trans
      (congrArg (side D x y).cls (outgoing h w p q))

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
