module
public import WeakUnits.NativeTranslations

@[expose] public section

/-! # A weak unit acts by the identity on the classes of all parallel arrows -/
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

def Weak (p : Cells.Hom (atoms N) x x) : Prop := (table h w).Weak k x (entry D p)

include w k in
theorem eq_left {p p' : Cells.Hom (atoms N) x y} (q : Cells.Hom (atoms N) y z)
    (c : ClassOf D _ p p') : ClassOf D _ (mul h p q) (mul h p' q) :=
  (computes h w k p q).symm.trans
    ((on_equal (entry D q) ((table h w).product k x y z (theta n).pt) c).trans
      (computes h w k p' q))

include w k in
theorem eq_right (p : Cells.Hom (atoms N) x y) {q q' : Cells.Hom (atoms N) y z}
    (c : ClassOf D _ q q') : ClassOf D _ (mul h p q) (mul h p q') :=
  (computes h w k p q).symm.trans
    ((on_equal' (entry D p) ((table h w).product k x y z (theta n).pt) c).trans
      (computes h w k p q'))

theorem assoc {l : A.X a} (p : Cells.Hom (atoms N) x y) (q : Cells.Hom (atoms N) y z)
    (r : Cells.Hom (atoms N) z l) :
    mul h (mul h p q) r = mul h p (mul h q r) :=
  (atoms N).laws.1 (high h x y z) (high h x z l) (high h y z l) (high h x y l) p q r

theorem acts {p : Cells.Hom (atoms N) x x} (s : Weak h w k p) :
    Acts (atoms N) ⟨d,h⟩ rfl (ClassOf D) p := by
  have e : ClassOf D _ (mul h p p) p := (computes h w k p p).symm.trans s.idem
  constructor
  · intro y t
    apply (s.left y (theta n).pt).one
    refine (left_value h w k p (mul h p t)).trans (Eq.trans ?_ (left_value h w k p t).symm)
    rw [← assoc]
    exact eq_left h w k t e
  · intro y t
    apply (s.right y (theta n).pt).one
    refine (right_value h w k (mul h t p) p).trans (Eq.trans ?_ (right_value h w k t p).symm)
    rw [assoc]
    exact eq_right h w k t e

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
