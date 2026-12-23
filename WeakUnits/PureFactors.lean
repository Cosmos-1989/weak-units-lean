module
public import WeakUnits.StageObstruction
public import WeakUnits.PureCoskeleton
public import WeakUnits.PartAsObject

@[expose] public section

/-! # Proper subpastings and downward closed subpresheaves on the pure site -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
abbrev Cell (P : SetPre (siteCat n)) := P.obj (peak n)
variable {p q r : Cell P}

def total (t : ¬ low n a) (s : P.obj a) : Cell P := P.res (principal t) s

theorem total_peak (s : Cell P) : total (peak_high n) s = s := by
  unfold total
  rw [← principal_unique (peak_high n) ((system n).active_id _),P.ident]

theorem total_res (f : (siteCat n).hom a b) (h : (system n).active f)
    (u : ¬ low n a) (v : ¬ low n b) (s : P.obj b) :
    total u (P.res f s) = total v s :=
  (P.comp _ _ _).trans (congrArg (fun g => P.res g s) (principal_comp u v h))

/-- One proper factor can be taken in any presentation. -/
inductive Direct (P : SetPre (siteCat n)) : Cell P → Cell P → Prop where
  | part {a b : (siteCat n).Obj} (h : ¬ low n a) (k : ¬ low n b) (s : P.obj b)
      (f : (siteCat n).hom a b) (w : ¬ (system n).active f) :
      Direct P (total h (P.res f s)) (total k s)

abbrev Factor (P : SetPre (siteCat n)) := Relation.TransGen (Direct P)

def Closed (D : Cell P → Prop) := ∀ ⦃q p⦄, Direct P q p → D p → D q

theorem Closed.down {D : Cell P → Prop} (h : Closed D) (v : Factor P q p) :
    D p → D q := by
  induction v with
  | single e => exact h e
  | tail _ e ih => exact fun g => ih (h e g)

/-- The auxiliary terminal object is omitted. Every actual lower-dimensional
    section is present, independently of the choice of D. -/
def sections {D : Cell P → Prop} (h : Closed D) : Part P where
  has := fun {a} s => a ≠ (siteCat n).pt ∧ ∀ t : ¬ low n a, D (total t s)
  stable := by
    intro a b f s g
    refine ⟨source_real f g.1,fun t => ?_⟩
    have u := positive_high f t g.1
    by_cases e : (system n).active f
    · rw [total_res f e t u s]
      exact g.2 u
    exact h (.part t u s f e) (g.2 u)

structure Step (p : Cell P) where
  old : Cell P → Prop
  closed : Closed old
  fresh : ¬ old p
  ready : ∀ ⦃q⦄, Direct P q p → old q

theorem prepend (e : Direct P r q) (v : Factor P q p) : Factor P r p := by
  induction v with
  | single u => exact .tail (.single e) u
  | tail _ u ih => exact .tail ih u

def canonical (p : Cell P) (h : ¬ Factor P p p) : Step p where
  old q := Factor P q p
  closed := fun _ _ e v => prepend e v
  fresh := h
  ready _ e := .single e

def Ranked (w : Cell P → Nat) := ∀ ⦃q p⦄, Direct P q p → w q < w p

def ranked (p : Cell P) {w : Cell P → Nat} (h : Ranked w) : Step p where
  old q := w q < w p
  closed := fun _ _ e k => Nat.lt_trans (h e) k
  fresh := Nat.lt_irrefl _
  ready _ e := h e

end Term

end
end WeakUnits.Theta.Positive.PureSite
