module
public import WeakUnits.BinaryActions
public import WeakUnits.MixedPointResolutions

@[expose] public section

variable {width : Nat}

/-! # Admissibility from the recursive hypotheses on the cell layers -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
noncomputable section

open Theta.Positive Family
namespace Native.Labels
open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
open Outer.DK (sends onHomAt)
open Pasting (HEquiv)

variable {B C : Type} {n d : Nat} {S : Signature B d width} {T : Signature C d width}
    {a : B} {b : C} {A : Layer S} {A' : Layer T} {N : System A.next (site n)}
    {N' : System A'.next (site n)} {h : d < width}
    {D : FamilyOf (n := n+1) (extend h N)}
    {E : FamilyOf (n := n+1) (extend h N')}
open NamedColumn (V Column Chart)
variable {R : Type} {U : Signature R d width} {Z : Layer U} {K : System Z.next (site n)}
    {F : FamilyOf (n := n+1) (extend h K)} {z : R}

namespace Binary
open Assembly (pairMarks)

open Arrays (LayerTest)
open Rect.Prolong.Tables (ProductCompatible)
open Mixed (Ready extend_ready factor)
variable {k : ProductCompatible (down D)} {l : ProductCompatible (down E)}
  (u : LayerTest D k) (v : LayerTest E l)

include u v in
theorem layers (δ : d+n+1 ≤ width)
    (p : ∀ t, Ready width (d+1) n (factor (down D t)))
    (q : ∀ t, Ready width (d+1) n (factor (down E t)))
    (c : Correct F) (a : B) (b : C) : Admissible D a E b F :=
  ⟨u.correct,v.correct,c,Mixed.pair (d := d) (by omega) (extend_ready u p a)
    (extend_ready v q b),fun _ _ _ _ => Mixed.pair (d := d+1) (by omega) (p _) (q _)⟩

include u v in
theorem outerRight (δ : d+n+1 ≤ width)
    (p : ∀ t, Ready width (d+1) n (factor (down D t)))
    (q : ∀ t, Ready width (d+1) n (factor (down E t)))
    (a : B) (b : C) : Admissible D a E b D := layers u v δ p q u.correct a b

include u v in
theorem outerLeft (δ : d+n+1 ≤ width)
    (p : ∀ t, Ready width (d+1) n (factor (down D t)))
    (q : ∀ t, Ready width (d+1) n (factor (down E t)))
    (a : B) (b : C) : Admissible E b D a D := layers v u δ q p u.correct b a

end Binary

end Native.Labels
end
end WeakUnits.Cells
