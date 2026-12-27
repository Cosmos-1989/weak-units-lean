module
public import WeakUnits.FourAdmissibility

@[expose] public section

/-! # Recovering every four-dimensional cell and its parallel boundary from the marked nerve -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf ClassOf atoms down Correct Related)
open Labels.Arrays (UnitMarking Admits point_marks)
open Disks (globes)
variable {U V W : Four.{0}}

open Native.String (readBead peel)
open Outer.Comparison (unitImage)
variable {B : Type} {d : Nat} {S : Signature B d} {A : Layer S}

def recover₁ (U : Four.{0}) (t : onDisk U 0) : Σ b, U.one.X b :=
  let u := readBead (first U) (theta 3).pt t
  ⟨u.1,u.2.node 0 (Nat.zero_le _)⟩

def recover₂ (U : Four.{0}) (t : onDisk U 1) : Σ b, U.two.X b :=
  let u := readBead (first U) (susp (theta 2).pt) t
  let v := peel (second U) (theta 2).pt u
  ⟨v.1,v.2.node 0 (Nat.zero_le _)⟩

def recover₃ (U : Four.{0}) (t : onDisk U 2) : Σ b, U.three.X b :=
  let u := readBead (first U) (susp (susp (theta 1).pt)) t
  let v := peel (second U) (susp (theta 1).pt) u
  let w := peel (third U) (theta 1).pt v
  ⟨w.1,w.2.node 0 (Nat.zero_le _)⟩

def recover₄ (U : Four.{0}) (t : onDisk U 3) : Σ b, U.four.X b :=
  let u := readBead (first U) (susp (susp (susp (theta 0).pt))) t
  let v := peel (second U) (susp (susp (theta 0).pt)) u
  let w := peel (third U) (susp (theta 0).pt) v
  peel (last U) (theta 0).pt w

theorem read_unit {L : Layer A.next} {i : Fin 4} {h : i.val = d} {R : Parallel L}
    {T : Type} {j : ∀ {b}, L.X b → T} (p : T → Σ b, L.X b)
    (s : ∀ {b} (v : L.X b), p (j v) = ⟨b,v⟩)
    {a : B} {x : A.X a} {u : Cells.Hom L x x}
    (m : unitImage L i h R j (j u)) : Acts L i h R u := by
  obtain ⟨b,y,t,r,e⟩ := m
  have z := (s t).symm.trans ((congrArg p e).trans (s u))
  cases z
  exact r

end
end WeakUnits.Cells.Native.FourNerve
