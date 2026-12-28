module
public import WeakUnits.PairLabelHoms

@[expose] public section

/-! # Products satisfy the boundary tests for the paired label -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n w : Nat}
    {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}

open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal ob)
open Outer.Action (hom)
open Rect.Multi (Top)
open Labels (point inner room)
open Labels.Joint (individual)
open Recognition (Covers)
open Pasting (HEquiv)
open Assembly (binary_complete)
variable {U : Tower w S n} {V : Tower w T n} {Y : B → Pre (theta n)} {Z : C → Pre (theta n)}
    (f : FaceMap R S) (g : FaceMap R T)

theorem covers (s : Recognition.Family U Y) (t : Recognition.Family V Z)
    (k : ∀ a, CompleteSegal (Y a)) (l : ∀ b, CompleteSegal (Z b))
    (r : Covers U s) (v : Covers V t) :
    Covers (product f g U V).obj (label f g s t) := by
  induction U generalizing C D with
  | last A =>
    cases V with
    | last L => exact ground f g s t r v
  | step h A U ih =>
    cases V with
    | step _ L V =>
      refine ⟨hits f g s t r.1 v.1,?_⟩
      let p := (first f g A L).next
      let q := (second f g A L).next
      have u := Recognition.hom_complete s k
      have w := Recognition.hom_complete t l
      have j := ih p q (individual s) (individual t) u w r.2 v.2
      have m := Recognition.hom_complete (label f g s t) (fun a => binary_complete (k _) (l _))
      exact (Recognition.covers_equiv (U := (product p q U V).obj)
        (individual (label f g s t)) (label p q (individual s) (individual t))
        (splitLabel f g s t) (split_label f g s t) m
        (fun a => binary_complete (u (p.map a)) (w (q.map a)))
        (fun a => boundary_equiv (pair_point f g s t a.src) (pair_point f g s t a.tgt))).mpr j

theorem recognize (r : U.Recursive) (s : V.Recursive) :
    Recognition.Recognized (product f g U V).obj (label f g U.label V.label) :=
  Recognition.recognize (fun a => binary_complete (U.complete (f.map a)) (V.complete (g.map a)))
    (fun a => top_prod (U.complete (f.map a)) (V.complete (g.map a))
      (Recognition.truncated r _) (Recognition.truncated s _))
    (covers f g _ _ U.complete V.complete (Recognition.canonical r) (Recognition.canonical s))

theorem recursive (r : U.Recursive) (s : V.Recursive) : (product f g U V).obj.Recursive :=
  (recognize f g r s).recursive

end
end WeakUnits.Cells.Native.Tower.Tensor
