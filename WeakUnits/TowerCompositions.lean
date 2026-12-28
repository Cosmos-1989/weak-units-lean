module
public import WeakUnits.CellUnits
public import WeakUnits.NativeFlagIdentity

@[expose] public section

/-! # Decomposing preservation of marks for a single binary operation -/

namespace WeakUnits.Cells.Native.Tower.Coord
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf ClassOf Related atoms down)
noncomputable section
variable {B C : Type} {d n w : Nat} {S : Signature B d w} {T : Signature C d w}
    {a : B}

variable {A : Layer S} {h : d < w} {R : Tower w S n} {U : Tower w A.next n}

open Disks (globes)
open Labels.Arrays
variable {i : Fin w} {b c : B}

def MarkedOp (R : Tower w S n) (p : S.P i a b c) : Prop :=
  ∀ (j : Fin n) (u : (R.system.atShape ((globes n).upper j)).X a)
    (v : (R.system.atShape ((globes n).upper j)).X b),
    (R.marks a).has j u → (R.marks b).has j v →
    (R.marks c).has j ((R.system.atShape _).op p u v)

def preservesLoops (h : d < w) (U : Tower w A.next n) (p : S.P i a b c) : Prop :=
  ∀ (x : A.X a) (y : A.X b) (s : Cells.Hom (atoms U.system) x x)
    (t : Cells.Hom (atoms U.system) y y), IsIdentity (step h A U).marks a x s →
    IsIdentity (step h A U).marks b y t → IsIdentity (step h A U).marks c (A.op p x y)
      ((atoms U.system).op (low p x x y y) s t)

theorem markedOp_step (p : S.P i a b c) : MarkedOp (step h A U) p ↔
    preservesLoops h U p ∧
    ∀ (x x' : A.X a) (y y' : A.X b), MarkedOp U (low p x x' y y') := by
  have m := Tower.unit_marks h U
  constructor
  · intro w
    constructor
    · intro x y f g l r
      apply (marked_identity m (A.op p x y) _).mp
      have s := w (0 : Fin (n+1)) _ _ ((marked_identity m x f).mpr l)
        ((marked_identity m y g).mpr r)
      exact (congrArg (((step h A U).marks c).has (0 : Fin (n+1))) (String.bead_mul
        (N := U.system) p f g)).mp s
    intro x x' y y' j u v l r
    exact (low_marks (U := (step h A U).marks) p j u v).mpr (w j.succ _ _ l r)
  rintro ⟨g,w⟩ j
  refine Fin.cases ?_ (fun j => ?_) j
  · intro f u l r
    obtain ⟨x,v,l',rfl⟩ := (m a f).mp l
    obtain ⟨y,t,r',rfl⟩ := (m b u).mp r
    exact (m c _).mpr ⟨A.op p x y,_,g x y v t l' r',(String.bead_mul
      (N := U.system) p v t).symm⟩
  intro f u l r
  obtain ⟨x,x',v,rfl⟩ := String.as_bead (N := U.system) (a := a) (x := (globes n).upper j) f
  obtain ⟨y,y',t,rfl⟩ := String.as_bead (N := U.system) (a := b) (x := (globes n).upper j) u
  exact (low_marks (U := (step h A U).marks) p j v t).mp (w x x' y y' j v t l r)

end
end WeakUnits.Cells.Native.Tower.Coord
