module
public import WeakUnits.ChosenLocalizations
public import WeakUnits.RecursiveRepresentatives

@[expose] public section

/-! # Theorem 1.2 and Corollary 15.2 through the enriched nerve of the recursive choices -/
namespace WeakUnits.Cells.Native.Globular.Replacement
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan
open Tamsamani Transfer
open Ordinary (Relative RelFun Change)
noncomputable section
variable {n m k l : Nat} {A B D : Model n}

namespace Chosen

open Tamsamani.Recursive.Essential (sets)

abbrev categoryOfModels (n : Nat) := CSS.completion (Enriched.marked (truncated n).contains)

abbrev compareToModels (n : Nat) : Tamsamani.Hom (CSS.presentation (source n)) (categoryOfModels n) :=
  CSS.map (ordinaryAction (n := n))

variable (R : Choice n)

theorem triangle :
    Homotopic ((base R).comp (compareToModels n)) (shown R) :=
  (commutes R).post (CSS.unit _)

theorem theorem_1_2 (R : Choice 4) :
    Presents (dk R) (base R) ∧ Presents (dk R) (shown R) ∧
    Homotopic ((base R).comp (compareToModels 4)) (shown R) ∧
    Invertible (compareToModels 4) ∧
    ∀ g : Tamsamani.Hom (CSS.presentation (source 4)) (categoryOfModels 4),
      Homotopic ((base R).comp g) (shown R) → Homotopic g (compareToModels 4) :=
  let h := represented R complete_theta
  ⟨original R,h,triangle R,(original R).criterion h (triangle R),
    fun _ t => (original R).reflect h.complete (t.trans (triangle R).symm)⟩

abbrev toTam (R : Choice 4) := along R (toSets 4) (MG.localize (MG.tam_ids 4))

theorem corollary_15_2 (R : Choice 4) :
    ∃ (f : Tamsamani.Hom (categoryOfModels 4) (CSS.presentation (sets.{0} 4)))
      (g : Tamsamani.Hom (CSS.presentation (sets.{0} 4)) (categoryOfModels 4)),
      Homotopic ((shown R).comp f) (toTam R) ∧
      Homotopic ((toTam R).comp g) (shown R) ∧
      Homotopic (Tamsamani.Hom.id _) (f.comp g) ∧
      Homotopic (Tamsamani.Hom.id _) (g.comp f) ∧
      Homotopic ((compareToModels 4).comp f) (CSS.induced (toSets 4)) := by
  have p := represented R complete_theta
  have q := along_presents R (toSets 4) Globular.corollary_15_2 (MG.presents (MG.tam_ids 4))
  obtain ⟨f,h,_,_⟩ := p.compare q
  obtain ⟨g,k,_,_⟩ := q.compare p
  exact ⟨f,g,h,k,p.reflect p.complete ((h.post g).trans k).symm,
    q.reflect q.complete ((k.post f).trans h).symm,
    (original R).reflect q.complete (((triangle R).post f).trans h)⟩

end Chosen
end
end WeakUnits.Cells.Native.Globular.Replacement
