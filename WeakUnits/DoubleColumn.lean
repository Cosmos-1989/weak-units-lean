module
public import WeakUnits.OrdinalInsertion

@[expose] public section

/-! # Splitting one outer column and copying its inner parameter -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Pasting (Arrow)
namespace Insertion
variable {m n l k : Nat} {J : Cat} {X Y Z : Shape J} {S : Support J} {W : Wide J}

def twice (X : Shape J) (i : Fin X.len) : Shape J := ⟨X.len+1,fun j => X.slot (copyOf i j)⟩

def diagonal (i : Fin X.len) : Theta.Hom X (twice X i) where
  outer := skipAt i
  inner j _ h := congrArg X.slot (of_copy h).symm ▸ J.unit (X.slot j)

theorem diagonal_inner (i : Fin X.len) (j : Fin (X.len+1)) :
    (diagonal i).inner (copyOf i j) j (copied i j) = J.unit _ := by
  unfold diagonal
  rfl

theorem positive (i : Fin X.len) : W.step.has (diagonal i) := by
  refine ⟨skip_strict i,?_⟩
  intro j k h
  obtain rfl := (of_copy h).symm
  exact W.unit _

theorem active (i : Fin X.len) : Support.Wreath.Active S (diagonal i) := by
  refine ⟨skip_active i,?_⟩
  intro j k h
  obtain rfl := (of_copy h).symm
  exact S.active_id _

variable {i : Fin X.len} {f : Theta.Hom X Y}

variable (p : Increasing f.outer) (c : Between f.outer i k)

theorem through {j : Fin (X.len+1)} {l : Fin Y.len} (e : Cross (expand p c) j l) :
    Cross f.outer (copyOf i j) l :=
  (congrArg (fun g => Cross g (copyOf i j) l) (erase_new p c)).mp (compose_cross (copied i j) e)

def lift (p : Increasing f.outer) (c : Between f.outer i k) : Theta.Hom (twice X i) Y where
  outer := expand p c
  inner _ l e := f.inner _ l (through (f := f) p c e)

theorem lift_pos (g : W.step.has f) (c : Between f.outer i k) : W.step.has (lift g.1 c) :=
  ⟨expand_strict g.1 c,fun _ _ e => g.2 _ _ (through (f := f) g.1 c e)⟩

theorem lift_active (g : Support.Wreath.Active S f) : Support.Wreath.Active S (lift p c) :=
  ⟨expand_active p c g.1,fun _ _ e => g.2 _ _ (through (f := f) p c e)⟩

theorem lift_eq : Theta.mul (diagonal i) (lift p c) = f := by
  refine Theta.Hom.ext (erase_new p c) ?_
  intro j l e b
  obtain ⟨s,u,v⟩ := split_cross (f := (diagonal i).outer) (g := (lift p c).outer) e
  obtain rfl := (of_copy u).symm
  exact (Theta.component _ (lift p c) _ _ _ u v e).trans (J.left _)

theorem determined {g h : Theta.Hom (twice X i) Y} (a : g.outer = h.outer)
    (e : Theta.mul (diagonal i) g = Theta.mul (diagonal i) h) : g = h := by
  refine Theta.Hom.ext a ?_
  intro j l q t
  have b := copied i j
  have w := Support.Wreath.inner_eq e _ _ (compose_cross b q) (compose_cross b t)
  have l₁ := (Theta.component (diagonal i) g _ _ _ b q (compose_cross b q)).trans (J.left _)
  have l₂ := (Theta.component (diagonal i) h _ _ _ b t (compose_cross b t)).trans (J.left _)
  exact l₁.symm.trans (w.trans l₂)

end Insertion

end
end WeakUnits.Cells.Plane
