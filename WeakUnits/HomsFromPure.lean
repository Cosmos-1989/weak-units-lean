module
public import WeakUnits.ReadingHoms
public import WeakUnits.FiveCensuses
public import WeakUnits.ReadingPureLabels

@[expose] public section

/-! # Recovering the component tests at the bottom of each iterated hom -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section

open Cells.Native Cells.Native.Levels

namespace Classified
open Pasting (Simp Map SimpIso)
open Pasting.Arc (fibre Covers Separates Rel to_fibre from_fibre)
open Pasting.Coordinates (joint)
variable {K L P Q : Simp} {I : Type} {s : Prop} {n m : Nat}

open Strings Collapse.Wreath
open Native.String (bead point)
open Native.Labels (inner room)
open FourNerve
open Positive

variable {B : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {N : System A.next (site n)} {h : d < 4} {T : Pre (theta (n+1))}

theorem inspect (s : Prop) (b : A.Ends)
    (q : Mor ((Native.extend h N).space b.wall) (Positive.restrict (site (n+1)) T))
    (l : I → (N.atShape (theta n).pt).X b) :
    Reads s T (Disks.start n)
      (fun i => if i then Native.Labels.point q b.tgt else Native.Labels.point q b.src)
      (fun i => (q.val _).app (m := 0) (bead (N := N) (x := (theta n).pt) (l i)))
      (Lists (K := (room b q).obj (theta n).pt) s
        (fun i => ((inner b q).val _).app (m := 0) (l i))) :=
  read_bottom (T := T) (a := Native.Labels.point q b.src) (b := Native.Labels.point q b.tgt)
    s (fun i => ((inner b q).val _).app (m := 0) (l i))

variable {D : Four.{0}} {X : Pre (theta 4)} {Z : Pre (siteCat 4)}
    (q : Mor (nerve D) (Positive.restrict (site 4) X)) (u : Presents X Z)

abbrev row₁ (b : (Cells.objects D.O).Ends) :=
  inner (N := first D) (h := by decide) b q
abbrev row₂ (b : D.one.Ends) :=
  inner (N := second D) (h := by decide) b (row₁ q b.wall)
abbrev row₃ (b : D.two.Ends) :=
  inner (N := third D) (h := by decide) b (row₂ q b.wall)
abbrev row₄ (b : D.three.Ends) :=
  inner (N := FourNerve.last D) (h := by decide) b (row₃ q b.wall)

abbrev restricted := (readPure u (all D) PUnit.unit).app q.plain

variable (k : InjectiveFibrant X) (c : ComponentComparison (restricted q u))

include c in
theorem objects_from_pure :
    Lists (K := X.obj (theta 4).pt) False (fun x : D.O => Native.Labels.point
      (N := first D) (h := by decide) q x) :=
  Lists.pull (u.equivalence ⟨_,Rect.pure_globe 4 _ (Disks.point 4)⟩)
    (fun _ => rfl) (read₀ _ c)

include k c

theorem arrows_from_pure (w : (Cells.objects D.O).Ends) :
    Lists (K := (room (N := first D) (h := by decide) w q).obj (theta 3).pt) False
      (fun x : D.one.X w => ((row₁ q w).val _).app (m := 0) (point (second D) x)) :=
  (inspect (N := first D) (h := by decide) False w q
    (fun x => point (second D) x)).pure u k (read₁ _ c w)

theorem planes_from_pure (w : D.one.Ends) :
    Lists (K := (room (N := second D) (h := by decide) w (row₁ q w.wall)).obj (theta 2).pt) False
      (fun x : D.two.X w => ((row₂ q w).val _).app (m := 0) (point (third D) x)) :=
  (inspect (N := second D) (h := by decide) False w (row₁ q w.wall)
    (fun x => point (third D) x)).up.pure u k (read₂ _ c w)

theorem cubes_from_pure (w : D.two.Ends) :
    Lists (K := (room (N := third D) (h := by decide) w (row₂ q w.wall)).obj (theta 1).pt) False
      (fun x : D.three.X w => ((row₃ q w).val _).app (m := 0) (point (FourNerve.last D) x)) :=
  (inspect (N := third D) (h := by decide) False w (row₂ q w.wall)
    (fun x => point (FourNerve.last D) x)).up.up.pure u k (read₃ _ c w)

theorem top_from_pure (w : D.three.Ends) :
    Lists (K := (room (N := FourNerve.last D) (h := by decide) w (row₃ q w.wall)).obj
      (theta 0).pt) True (fun x : D.four.X w => ((row₄ q w).val _).app (m := 0) x) :=
  (inspect (N := FourNerve.last D) (h := by decide) True w (row₃ q w.wall)
    id).up.up.up.pure u k (read₄ _ c w)

end Classified

end
end WeakUnits.Theta.Indexed
