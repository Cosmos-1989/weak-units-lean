module
public import WeakUnits.RowSpineAssembly

@[expose] public section

/-! # Recognition of the row marking on consecutive edges and uniqueness on cones -/
namespace WeakUnits.Cells.Native.ModelFor.Spine
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Rect (block uniform)
open Rect.Prolong.Tables (Names Face sub)
open Row (ord)
open Labels.Arrays (admissible)
open Unital.Blocks (pick)
open Unital.Extension.Pin (unitStep)
open Disks (globes)
noncomputable section
variable {B : Type} {n d w m : Nat} {S : Signature B d w} {L : Layer S}
    {V : Tower w L.next n} {j : d < w} {a : B} {s t : (theta n).Obj}
open Cells.Native.Globular (Model Arrow)
open ModelFor.Horizontal (face diagram marks)
variable {X : Model (n+1)} {l : Nat}
open ModelFor.Horizontal (marks face)
theorem marked {j : Fin n} (u : Value X m ((globes n).upper j)) :
    (marks X m).has j u ↔ ∀ i, (marks X 1).has j (edgeAt i u) := by
  constructor
  · exact fun e i => (face X (unitStep i)).keep j u e
  obtain ⟨V,r⟩ := X
  cases V with
  | step h A W =>
    intro e
    apply (Rows.column_test (V := W) PUnit.unit (m := m) h j u).mpr
    intro i
    have a := (Rows.column_test (V := W) PUnit.unit (m := 1) h j _).mp (e i)
    erw [edge r i] at a
    exact a (0 : Fin 1)

variable {P : Space (site n)} {D : Marking (globes n) P}
abbrev Leg (D : Marking (globes n) P) (X : Model (n+1)) (m : Nat) :=
  Marking.Hom D (marks X m)

theorem act_seq (f : Leg D X m) (u : Face l m) {k : Nat} (x : (P.obj t).obj k) :
    act u ((f.map.val t).app x) = (((f.seq (face X u)).map.val t).app x) := by
  obtain ⟨V,r⟩ := X
  cases V
  rfl

theorem leg_eq {f : Leg D X m} {g : Leg D X l} (u : Face l m)
    (e : f.seq (face X u) = g) {k : Nat} (x : (P.obj t).obj k) :
    act u ((f.map.val t).app x) = (g.map.val t).app x :=
  (act_seq f u x).trans (congrArg (fun a : Leg D X l => (a.map.val t).app (m := k) x) e)

theorem joint {f g : Leg D X m}
    (p : ∀ i : Fin (m+1), f.seq (face X (pick i)) = g.seq (face X (pick i)))
    (q : ∀ i : Fin m, f.seq (face X (unitStep i)) = g.seq (face X (unitStep i))) :
    f = g := by
  apply Marking.Hom.ext
  apply Mor.ext
  intro t k x
  exact unique (X := X) (m := m) (t := t)
    (fun i => (leg_eq (pick i) (p i) x).trans (act_seq g (pick i) x).symm)
    (fun i => (leg_eq (unitStep i) (q i) x).trans (act_seq g (unitStep i) x).symm)

end
end WeakUnits.Cells.Native.ModelFor.Spine
