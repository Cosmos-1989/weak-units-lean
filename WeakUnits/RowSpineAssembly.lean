module
public import WeakUnits.RowSpineValues

@[expose] public section

/-! # Existence and uniqueness of a row with prescribed vertices and consecutive edges -/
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
open ModelFor.Horizontal (face diagram marks root)
variable {X : Model (n+1)} {l : Nat}
variable {A : Layer (initial (n+1))} {W : Tower (n+1) A.next n} {h : 0 < n+1}
def start (W : Tower (n+1) A.next n) (t : (theta n).Obj)
    (x : String W.system PUnit.unit (block 0 t)) := x.node 0 (Nat.zero_le _)

theorem zero_start (x : String W.system PUnit.unit (block 0 t)) :
    zero W t (start W t x) = x := by
  apply String.ext
  · intro k a
    obtain rfl := Nat.eq_zero_of_le_zero a
    rfl
  · intro i
    exact Fin.elim0 i

theorem bead_for (r : (Tower.step h A W).Recursive)
    (x : String W.system PUnit.unit (block 1 t))
    {p q : String W.system PUnit.unit (block 0 t)}
    (e : vertexAt (X := root r) (m := 1) (t := t) 0 x = p)
    (f : vertexAt (X := root r) (m := 1) (t := t) 1 x = q) :
    ∃ z : (W.system.atShape t).X (bd (start W t p) (start W t q)),
      String.bead (N := W.system) z = x := by
  subst p q
  obtain ⟨i,j,z,a⟩ := String.as_bead x
  subst x
  exact ⟨z,rfl⟩

theorem build_row (X : Model (n+1)) (t : (theta n).Obj)
    (v : Fin (m+1) → Value X 0 t) (e : Fin m → Value X 1 t)
    (l : ∀ i, vertexAt 0 (e i) = v i.castSucc)
    (p : ∀ i, vertexAt 1 (e i) = v i.succ) :
    ∃ u : Value X m t, (∀ i, vertexAt i u = v i) ∧ (∀ i, edgeAt i u = e i) := by
  obtain ⟨V,r⟩ := X
  cases V with
  | step h A W =>
    let f := fun i => bead_for r (t := t) (e i) (l i) (p i)
    let x : String W.system PUnit.unit (block m t) :=
      ⟨fun k b => start W t (v ⟨k,Nat.lt_succ_of_le b⟩),fun i => (f i).choose⟩
    exact ⟨x,fun i => (vertex r i x).trans (zero_start (v i)),
      fun i => (edge r i x).trans (f i).choose_spec⟩

theorem unique {x y : Value X m t} (e : ∀ i, vertexAt i x = vertexAt i y)
    (f : ∀ i, edgeAt i x = edgeAt i y) : x = y := by
  obtain ⟨V,r⟩ := X
  cases V with
  | step h A W =>
    apply String.ext
    · intro k b
      exact congrArg (start W t) (e ⟨k,Nat.lt_succ_of_le b⟩)
    intro i
    have z := congrArg (String.readBead W.system t)
      (((edge r i x).symm.trans (f i)).trans (edge r i y))
    erw [String.decode,String.decode] at z
    exact (Sigma.mk.inj z).2

end
end WeakUnits.Cells.Native.ModelFor.Spine
