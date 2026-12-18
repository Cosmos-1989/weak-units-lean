module
public import WeakUnits.SelectedBinary

@[expose] public section

/-! # Multiplication in the top direction is sent to a composition witness -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

namespace Mark
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    (h : d < 4) {L : Layer A.next} (N : Mark M.inside L)
    {X : Pre (theta (n+1))} (p : Values (M.select G h) X)
    (w : ∀ {a} (t : L.X a), G.has (a := a) (x := (theta n).pt) (N.val t))
    {x y z : A.X a}

theorem bin_out (hi : i.val = d) (s : Cells.Hom L x y) (t : Cells.Hom L y z) :
    (F.nerve a).res (leg (theta n).pt .out) ((M.bin G N w s t).label M G) =
      (N.val (Cells.times L i hi s t)).val := by
  let k : A.Join i (Ends x y) (Ends y z) (Ends x z) := .top hi x y z
  have l : (N.val (Cells.times L i hi s t)).val =
      product (F.spine_at a) (x := (theta n).pt) (N.val s).val (N.val t).val :=
    (congrArg Subtype.val (N.mul k s t)).trans
      ((F.graph (x := (theta n).pt) (M.face.joint k) (N.val s) (N.val t)).2 hi rfl rfl)
  exact ((Triangle.value (K := F.nerve a) (x := (theta n).pt)
    ⟨_,M.bin_first G N w s t,M.bin_second G N w s t,rfl⟩ (F.spine_at a)).symm).trans l.symm

theorem triangle (hi : i.val = d) (s : Cells.Hom L x y) (t : Cells.Hom L y z) :
    Outer.Tri X (M.lab G h N p w s) (M.lab G h N p w t)
      (M.lab G h N p w (Cells.times L i hi s t)) := by
  let b := M.bin G N w s t
  have r := fun j => (p.natural (a := a) (leg (theta n).pt j)
    (positive_leg (site n) _ _) (b.label M G) (b.valid M G h)).symm
  exact ⟨p.val _ (b.valid M G h),(r .fst).trans (p.congr (M.bin_first G N w s t)),
    (r .snd).trans (p.congr (M.bin_second G N w s t)),
    (r .out).trans (p.congr (M.bin_out G N w hi s t))⟩

variable {Z : Pasting.Simp} (E : Boundary (restrict (site n).step X) Z)

def Full := ∀ {a} (x y : A.X a) (f : (Outer.arr X).obj 0),
  (Outer.dom X).app f = M.tip G h p x → (Outer.cod X).app f = M.tip G h p y →
    ∃ s : Cells.Hom L x y, Outer.Same E (M.lab G h N p w s) f

def compare (hi : i.val = d) (o : M.Full G h N p w E) : Outer.Comparison E L i hi where
  point := M.tip G h p
  label := M.lab G h N p w
  source := M.lab_src G h N p w
  target := M.lab_tgt G h N p w
  triangles := M.triangle G h N p w hi
  onto := o

end Mark
end
end Family
end WeakUnits.Cells
