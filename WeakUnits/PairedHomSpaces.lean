module
public import WeakUnits.FoldedProducts
public import WeakUnits.BinaryRealization

@[expose] public section

/-! # Pairs of complete targets and their top hom fibres -/

namespace WeakUnits.Cells.Native.Tower.Tensor
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal ob)
open Outer.Action (hom)
open Rect.Multi (Top top_iff truncated_prod)
open Pasting (HEquiv Truncated SimpIso)
open Assembly (twoIso binary_complete)
noncomputable section
variable {n : Nat}

section
variable {X Y : Pre (theta (n+1))} (a b : (ob (C := theta n) X).obj 0)
    (c d : (ob (C := theta n) Y).obj 0)

def splitAt (t : (theta n).Obj) :
    SimpIso ((hom (C := theta n) (X.prod Y) (a,c) (b,d)).obj t)
      (((hom X a b).prod (hom Y c d)).obj t) where
  to :=
    { app v := (⟨v.val.1,congrArg Prod.fst v.property.1,congrArg Prod.fst v.property.2⟩,
        ⟨v.val.2,congrArg Prod.snd v.property.1,congrArg Prod.snd v.property.2⟩)
      natural _ _ := rfl }
  inv :=
    { app v := ⟨(v.1.val,v.2.val),Prod.ext v.1.property.1 v.2.property.1,
        Prod.ext v.1.property.2 v.2.property.2⟩
      natural _ _ := rfl }
  left _ := rfl
  right _ := rfl

def splitHom :
    Transform (hom (C := theta n) (X.prod Y) (a,c) (b,d)) ((hom X a b).prod (hom Y c d)) :=
  ⟨fun t => (splitAt a b c d t).to,fun _ _ => rfl⟩

theorem split_equiv : Realization.Pointwise (splitHom a b c d) :=
  fun t => HEquiv.of_iso (splitAt a b c d t)
end

theorem top_prod {X Y : Pre (theta n)} (k : CompleteSegal X) (l : CompleteSegal Y)
    (r : Top X) (s : Top Y) : Top (X.prod Y) := by
  induction n with
  | zero =>
    let D : Bool → Pasting.Simp := fun i => if i then Y.obj () else X.obj ()
    have h : ∀ i, Truncated (D i) := by intro i; cases i; exact r; exact s
    change Truncated ((X.prod Y).obj ())
    exact Truncated.pull (object_kan (binary_complete k l).fibrant.injective ())
      (HEquiv.of_iso (twoIso D).symm) (truncated_prod h)
  | succ n ih =>
    apply (top_iff (binary_complete k l)).mpr
    rintro ⟨a,c⟩ ⟨b,d⟩
    exact Top.reflect ((binary_complete k l).hom (a,c) (b,d))
      (binary_complete (k.hom a b) (l.hom c d)) (splitHom a b c d)
      (split_equiv a b c d) (ih (k.hom a b) (l.hom c d) (r.homs k a b) (s.homs l c d))

end
end WeakUnits.Cells.Native.Tower.Tensor
