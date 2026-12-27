module
public import WeakUnits.FactorsDiagram

@[expose] public section

/-! # From comparison at each arrow to all natural paths -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Positive Positive.PureSite
open Cells Cells.Native Cells.Native.Diagram
open Theta.Positive.PureSite.Term (Closed sections)
open PathRestriction (Solves)
noncomputable section
namespace Action
variable {J : Category.{0,0}} {n : Nat} {N : J.Obj → System initial.{0} (site n)}
    {E : J.Obj → Type} (L : ∀ a, Alphabet (N a) (E a))
    (M : Action J (fun a => pureNerve (N a)) (fun a => (L a).core))
    {Z : Target J (siteCat n)}

/-- Arrowwise comparison on one and the same pair of endpoints implies
natural comparison for all stable closed families, including pairs of them. -/
theorem comparison (e : Fin 2 → (maps M.total Z).obj 0) (h : Z.Splitting)
    (k : ∀ a, InjectiveFibrant (Z.obj a))
    (u : ∀ {a b} (f : J.Hom a b), (L b).Comparison
      (fun j => (allLabels _ _).app ((cross M.total Z f).app (e j)))) :
    Comparison L M e := by
  refine ⟨M.parts.finish h k e (fun f => (u f).whole.all),?_,?_,?_⟩
  · intro F
    apply Parts.between _ _ _ h k e
    intro a b f
    exact ((u f).family (F.closed b)).all
  · intro F D i
    apply Parts.between _ _ _ h k e
    intro a b f
    exact ((u f).between (F.closed b) (D.closed b) (i b)).all
  intro F
  apply Parts.finish _ h k e
  intro a b f
  exact ((u f).finish (F.closed b)).all

end Action
end
end WeakUnits.Theta.Indexed
