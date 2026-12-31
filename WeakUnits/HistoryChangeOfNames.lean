module
public import WeakUnits.IntrinsicStrictChains

@[expose] public section

/-! # Coherence of renumbering for histories and all their cuts -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open Rewriting (Cell3 Steps3 top3 model3)
open Rewriting.Computad Rewriting.Computad.Occurrences Rewriting.Syntax Words Cutting
open Rewriting.Marked (Graph precedes)
noncomputable section
variable (P : Internal.Computad) {a : TopCells 3 P.T} {l k : Steps3 P.syntax₃}
variable {p q : List (TopCells 3 P.T)} {U V : List (E (P.top a) → Bool)}

def rename (h : P.Runs₃ a l) (g : P.Runs₃ a k) : Fin l.length → Fin k.length :=
  (change_names (P.numbering h) (P.numbering g)).choose

theorem relabelled (h : P.Runs₃ a l) (g : P.Runs₃ a k) :
    Relabels (P.numbering h) (P.numbering g) (P.rename h g) :=
  (change_names _ _).choose_spec

theorem rename_refl (h : P.Runs₃ a l) : P.rename h h = id :=
  Relabels.unique (P.relabelled h h) (Relabels.refl _)

theorem rename_comp {m : Steps3 P.syntax₃}
    (h : P.Runs₃ a l) (g : P.Runs₃ a k) (e : P.Runs₃ a m) :
    P.rename g e ∘ P.rename h g = P.rename h e :=
  Relabels.unique (Relabels.comp (P.relabelled h g) (P.relabelled g e)) (P.relabelled h e)

theorem rename_name (h : P.Runs₃ a l) (g : P.Runs₃ a k) :
    P.name g ∘ P.rename h g = P.name h :=
  Relabels.unique (Relabels.comp (P.relabelled h g) (P.labels_occurrences g))
    (P.labels_occurrences h)

theorem rename_cuts (h : P.Runs₃ a l) (g : P.Runs₃ a k) (s : StringOf P.T p a)
    {D : List (Fin k.length → Bool)} {F : List (Fin l.length → Bool)}
    (d : P.readsCuts k p D) (t : P.readsCuts l p F) :
    D.map (fun v => v ∘ P.rename h g) = F := by
  obtain ⟨U,u,_⟩ := P.intrinsic_exists s
  have e₁ := ((orbitEvents k).equal (reads_iff.mp d) (reads_iff.mp (P.history_cuts g u))).mp rfl
  have e₂ := ((orbitEvents l).equal (reads_iff.mp t) (reads_iff.mp (P.history_cuts h u))).mp rfl
  rw [e₁,e₂,inHistory,inHistory,List.map_map]
  exact List.map_congr_left (fun v _ => congrArg (fun f => v ∘ f) (P.rename_name h g))

end
end WeakUnits.StrictTower.Globes.Internal.Computad
