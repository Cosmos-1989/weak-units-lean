module
public import WeakUnits.SurvivingBlocks

@[expose] public section

/-! # Recover active ordinal maps by counting completed blocks in each finer slot -/

namespace WeakUnits.Cutting
open Join Orders CutMaps
noncomputable section
variable {E : Type} {R : E → E → Prop} {P Q S : E → Prop} {n m l : Nat}

namespace Ranked
variable {A B D : Ranked R P}

open Pasting (Arrow)
open Theta.Support.Ordinal (Active)

variable (A : Ranked R P) (B' : Ranked R Q) (j : ∀ x, Q x → P x)

def Counts (u : Arrow A.size B'.size) : Prop :=
  ∀ i hi (x : Subtype Q), (B'.block x).val < u.atV i hi ↔
    (A.block (includeEvent j x)).val < i

theorem counts_iff (u : Arrow A.size B'.size) :
    A.Counts B' j u ↔ Scale.Tracks A.scale B'.scale u := by
  constructor
  · intro h i hi
    change B'.initial (u.atV i hi) = Levels.mask Q (A.initial i)
    funext x
    by_cases e : Q x
    · simp only [Levels.mask,ite_eq_left e]
      exact Bool.eq_iff_iff.mpr ((B'.at_event ⟨x,e⟩ _).trans
        ((h i hi ⟨x,e⟩).trans (A.at_event (includeEvent j ⟨x,e⟩) i).symm))
    simp only [Levels.mask,ite_eq_right e]
    exact Bool.eq_false_iff.mpr fun v => e (B'.mem.mp v).choose
  intro h i hi x
  have e : B'.initial (u.atV i hi) x.val = Levels.mask Q (A.initial i) x.val :=
    congrFun (h i hi) x.val
  simp only [Levels.mask,ite_eq_left x.property] at e
  exact (B'.at_event x _).symm.trans ((iff_of_eq (congrArg (· = true) e)).trans
    (A.at_event (includeEvent j x) i))

theorem active_iff (h : Listed E) :
    Refines (A.restrict h j) B' ↔
      ∃ u, Active u ∧ A.Counts B' j u ∧ ∀ v, A.Counts B' j v → v = u := by
  rw [cuts_iff,restrict_cuts,Scale.ordinal A.scale B'.scale j]
  exact exists_congr fun u => and_congr_right fun _ =>
    and_congr (counts_iff _ _ _ _).symm (forall_congr' fun v =>
      imp_congr (counts_iff _ _ _ _).symm Iff.rfl)

theorem counts_comp {D' : Ranked R S} {k : ∀ x, S x → Q x}
    {u : Arrow A.size B'.size} {v : Arrow B'.size D'.size}
    (p : A.Counts B' j u) (q : B'.Counts D' k v) :
    A.Counts D' (fun x e => j x (k x e)) (u.comp v) :=
  fun i hi x => (q _ (u.bound i hi) x).trans (p i hi (includeEvent k x))

end Ranked
end
end WeakUnits.Cutting
