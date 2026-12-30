module
public import WeakUnits.IntermediateComparison
public import WeakUnits.AttachmentFibreMap

@[expose] public section

/-! # A common trivial fibration model coming from an actual intermediate lift -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n : Nat} {K L : Simp} {U : Sub K}
namespace Stage.Intermediate
open Problem (read read_old read_given read_nat)
open Pasting (TrivialFibration)
variable {S : Stage B} {d : Problem B T U}
open Diagram.Base (constants)
open Pasting.Fork (obj last pair alongLeft)
variable (S : Stage B) (d : Problem B T U)
open Pasting.Fillers (commonFibre forgetPath sendPath forgetPath_trivial sendPath_trivial)
open Diagram.Base (fibreOfConstants)
variable {R : Support C} (a : S.Proper R) (fibrant : SegalFibrant R T)
include a fibrant

theorem span (u : (choices S d).obj 0) :
    ∃ (L : Simp) (f : Map L (matchingPairs S d))
        (g : Map L (fibreOfConstants (obstruction u))),
      TrivialFibration f ∧ TrivialFibration g ∧
      f.thenMap (last _ _) = g.thenMap (last _ _) := by
  unfold fibreOfConstants obstruction Stage.obstruction
  rw [Diagram.Base.named_readCone]
  let b := constants S.punctured (S.target d)
  exact ⟨commonFibre u (observe S d) b,forgetPath u _ _,sendPath u _ _,
    forgetPath_trivial u _ _ (acyclic a fibrant d),sendPath_trivial u _ _ (observe_kan S d fibrant.injective),rfl⟩

theorem extension_fibre (u : (choices S d).obj 0) :
    ∃ (e : Map d.solutions (fibreOfConstants (obstruction u))),
      HEquiv e ∧ e.thenMap (last _ _) = d.localize S.globe.label := by
  obtain ⟨L,f,g,l,r,w⟩ := span S d a fibrant u
  obtain ⟨q,h⟩ := l.lift_map (assembleSolution S d)
  have m : HEquiv q := HEquiv.cancel_right (HEquiv.of_trivial l)
    (h.symm ▸ matches_equiv S d fibrant.injective)
  refine ⟨q.thenMap g,m.comp (.of_trivial r),?_⟩
  exact Map.ext fun t => (congrArg (fun v => Map.app v (q.app t)) w.symm).trans
    (congrArg (Pasting.Fork.last _ _).app (congrArg (fun v => Map.app v t) h))

theorem criterion (u : (choices S d).obj 0) :
    Nonempty (d.solutions.obj 0) ↔ ∃ z, Pasting.Homotopic (obstruction u)
      ((Pasting.Fillers.terminate _).thenMap (Pasting.Fillers.basepoint z)) :=
  Stage.obstruction_iff a fibrant ((unpack S d).app u)

end Stage.Intermediate

end WeakUnits.Theta.Attachment
