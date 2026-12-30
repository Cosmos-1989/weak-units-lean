module
public import WeakUnits.PackingLower

@[expose] public section

/-! # Repack the inner labels without changing the values of arbitrary positive faces -/
namespace WeakUnits.Cells.Native.Pack
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Fibres (Ops Strict)
noncomputable section
variable {B : Type} {C : B → Type} {n d e w v : Nat} {S : Signature B d w}
    {T : ∀ a, Signature (C a) e v} {a b c : B} {i j : Fin w}
    {L : ∀ a, Layer (T a)} {U : ∀ a, Tower v (L a).next n}
    {s : ∀ a, C a} {h : d < w} {k : e < v}
variable (P : Data S (towers k L U) s) {X Y : Shape (theta n)} {t u : (theta n).Obj}
abbrev Words (a : B) (X : Shape (theta n)) := String (system (inner P)) a X

def unpack (r : Words P a X) : Row U s a X := ⟨r.node,r.cell⟩

def repack (r : Row U s a X) : Words P a X := ⟨r.node,r.cell⟩

variable (h : d < w)
theorem interval {l u : Nat} (r : Words P a X) (e : l < u) (g : u ≤ X.len)
    (f : String.Pick (site n) X t l u) :
    r.read h l u e g f = (unpack P r).read k l u e g f := by
  induction e with
  | refl => rw [String.singleton,String.singleton]; rfl
  | @step m z ih =>
    rw [String.snoc _ _ z,String.snoc _ _ z]
    refine (top_rule P (i := ⟨d,h⟩) rfl _ _).trans ?_
    exact String.pairEq (higher P) (ih (Nat.le_of_lt g) (f.clip (Nat.le_refl l)
      (Nat.le_succ m))) rfl

theorem along (r : Words P a Y) (g : Theta.Hom X Y) (f : (site n).step.has g) :
    unpack P (r.along h g f) = (unpack P r).along k g f := by
  refine String.ext (fun _ _ => rfl) ?_
  intro j
  exact heq_of_eq (interval P h r (f.1.step j) (Theta.Hom.outer g |>.bound _ j.isLt)
    (String.picked g f j))

theorem mult (p : S.P i a b c) (r : Words P a X) (z : Words P b X) :
    unpack P (String.mul p r z) = product P p (unpack P r) (unpack P z) := by
  refine String.ext (fun j l => (at_vertex P p (unpack P r) (unpack P z) j l).symm) ?_
  intro j
  exact (heq_of_eq (low_rule P p (t := X.slot j) (r.cell j) (z.cell j))).trans
    (component P p (unpack P r) (unpack P z) j).symm

end
end WeakUnits.Cells.Native.Pack
