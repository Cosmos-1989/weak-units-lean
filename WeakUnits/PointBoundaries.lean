module
public import WeakUnits.CellularTower

@[expose] public section

variable {width : Nat}

/-! # Cells of the walking point over every boundary -/

namespace WeakUnits.Cells.Native.J
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down)
open Labels.Arrays
open Labels.Arrays.PointModel (indiscrete level vertex selectObj)
noncomputable section
variable {B C : Type} {d m n : Nat} {S : Signature B d width} {T : Signature C d width}
    {A : Layer S} {a : B}

open Labels.Arrays.PointModel
open Tower (Strict)
open Tower.Coord

variable {R : Tower width S n} {V : Tower width T n} {δ : d+n ≤ width} {f : FaceMap S T}

/-- Every fibre is inhabited and the top fibres have one element. -/
def Filled : {B : Type} → {d n : Nat} → {S : Signature B d width} → Tower width S n → Prop
  | _,_,_,_,.last A => ∀ a, Nonempty (A.X a) ∧ Subsingleton (A.X a)
  | _,_,_,_,.step _ A U => (∀ a, Nonempty (A.X a)) ∧ Filled U

theorem above_filled (A : Layer S) (g : ∀ a, Nonempty (A.X a)) (n : Nat) (e : d+(n+1) ≤ width) :
    Filled (above A n e) := by
  induction n generalizing B d with
  | zero => exact ⟨g,fun _ => ⟨⟨()⟩,inferInstanceAs (Subsingleton Unit)⟩⟩
  | succ n ih => exact ⟨g,ih (level A) (fun b => ⟨PointModel.gen A b⟩) _⟩

theorem point_filled (d n) (e : d+n ≤ width) : Filled (point d n e) := by
  cases n with
  | zero => exact fun _ => ⟨⟨()⟩,inferInstanceAs (Subsingleton Unit)⟩
  | succ n => exact above_filled _ (fun _ => ⟨()⟩) n _

theorem Filled.existsCell (r : Filled R) (a : B) : Nonempty (R.layer.X a) := by
  cases R with
  | last => exact (r a).1
  | step => exact r.1 a

theorem Filled.same (r : Filled R) (a : B) (x y : R.layer.X a) :
    equivalent R a x y := by
  induction R with
  | last => exact (r a).2.elim x y
  | step h A U ih =>
    obtain ⟨p⟩ := Filled.existsCell r.2 (bd x y)
    obtain ⟨q⟩ := Filled.existsCell r.2 (bd y x)
    have l := ih r.2
    exact ⟨p,q,⟨fun _ _ => l _ _ _,fun _ _ => l _ _ _⟩,
      ⟨fun _ _ => l _ _ _,fun _ _ => l _ _ _⟩⟩

theorem Filled.loops {U : Tower width A.next n} (r : Filled U) (h : d < width) {x : A.X a}
    (p : Cells.Hom U.layer x x) : UnitCell h U p :=
  ⟨fun _ _ => r.same _ _ _,fun _ _ => r.same _ _ _⟩

theorem Filled.preserves (s : Filled V) (u : Strict f R V) : u.preservesCells := by
  induction u with
  | last => trivial
  | step p q ih => exact ⟨fun _ _ _ _ => Filled.loops s.2 _ _,ih s.2⟩

theorem Filled.dk (r : Filled R) (s : Filled V) (u : Strict f R V) : u.cellDK := by
  induction u with
  | last p =>
    intro a
    obtain ⟨x⟩ := (r a).1
    exact ⟨fun i j _ => (r a).2.elim i j,fun y => ⟨x,(s _).2.elim _ _⟩⟩
  | step p q ih =>
    exact ⟨fun a y => (r.1 a).elim fun x => ⟨x,s.same _ _ y⟩,ih r.2 s.2⟩

end
end WeakUnits.Cells.Native.J
