module
public import WeakUnits.SquareClassesInStrictTowers

@[expose] public section

/-! # Computing the strict comparison directly from a history and prefix sets -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open Rewriting (Cell3 Steps3 top3 model3)
open Rewriting.Computad Rewriting.Syntax Words
noncomputable section
variable (P : Internal.Computad) {a : TopCells 3 P.T} {p q : List (TopCells 3 P.T)}
    {l : Steps3 P.syntax₃}
open Rewriting.Marked (Graph precedes)
variable {D F : List (Fin l.length → Bool)}

def readsCuts (l : Steps3 P.syntax₃) (p : List (TopCells 3 P.T))
    (D : List (Fin l.length → Bool)) :=
  reads (orbitEvents l).run (P.factorClasses p) D

theorem ideal_of_string (h : P.Runs₃ a l) (s : StringOf P.T p a) :
    ∃ D, P.readsCuts l p D ∧ ∀ F, P.readsCuts l p F → F = D :=
  (list_iff _ _).mp (read_product (P.presents_history h) (P.underlying_product s))

theorem flag_of_cuts (v : P.readsCuts l p D) : flags (precedes l) D :=
  (orbitEvents l).matches_chain (reads_iff.mp v)

theorem string_of_ideal (h : P.Runs₃ a l) (k : ¬ Identity P.T a)
    (d : flags (precedes l) D) :
    ∃ p, StringOf P.T p a ∧ P.readsCuts l p D ∧
      ∀ q, StringOf P.T q a → P.readsCuts l q D → q = p := by
  obtain ⟨s,t,w⟩ := (flags_iff (mt (P.empty_word h).mpr k) D).mp d
  have g := decomposes_iff.mpr ((orbitEvents l).matches_factors (reads_iff.mp t))
  obtain ⟨p,u,rfl,r⟩ := (P.decode h s).mp g
  exact ⟨p,u,t,fun q f m => r q f (w _ m)⟩

theorem cuts_equal (u : StringOf P.T p a) (v : StringOf P.T q a)
    (g : P.readsCuts l p D) (t : P.readsCuts l q F) : p = q ↔ D = F :=
  (Iff.intro (congrArg P.factorClasses) (P.classes_injective u v)).trans
    ((orbitEvents l).equal (reads_iff.mp g) (reads_iff.mp t))

theorem cuts_refine (h : P.Runs₃ a l) (u : StringOf P.T p a) (v : StringOf P.T q a)
    (g : P.readsCuts l p D) (t : P.readsCuts l q F) :
    Finer (model3 P.syntax₃) (P.top a).val (P.underlyingTerms p) (P.underlyingTerms q) ↔
      D.Sublist F :=
  (P.refine_classes h u v).symm.trans (sublist_iff g t)

end
end WeakUnits.StrictTower.Globes.Internal.Computad
