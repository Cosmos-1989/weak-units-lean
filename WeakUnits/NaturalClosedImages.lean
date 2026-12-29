module
public import WeakUnits.ClosedDomainImages
public import WeakUnits.DiagramRise
public import WeakUnits.NaturalFactors

@[expose] public section

/-! # Natural comparison on the full nerve for all stable closed families -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Ordinary Indexed
noncomputable section
open Site.PathRestriction (Solves)
open Cells Cells.Native Cells.Native.Diagram
open Indexed.Action (Factors)
variable {J : Category.{0,0}} {n : Nat} {N : J.Obj → System initial.{0} (site n)}
    {I : J.Obj → Type} (L : ∀ a, Alphabet (N a) (I a))
    (M : Action J (fun a => pureNerve (N a)) (fun a => (L a).core))
    {Z : Source J (siteCat 4)} (H : Rise M.total Z) {R : Indexed.Target J (siteCat 4)}

abbrev seeds := H.push M.parts

abbrev expanded (A : Factors L M) := H.push A.domain

theorem contains (A : Factors L M) (a) : Below ((seeds L M H).part a) ((expanded L M H A).part a) :=
  (H.below a _ _).mpr (A.base a)

variable (e : Fin 2 → (maps Z R).obj 0)

structure Natural : Prop where
  whole : Solves (project (seeds L M H).inclusion R) e
  family : ∀ A : Factors L M,
    Solves (project ((seeds L M H).inclusionInto (expanded L M H A) (contains L M H A)) R)
      (fun j => (project (expanded L M H A).inclusion R).app (e j))
  between : ∀ (A D : Factors L M)
    (i : ∀ a, Below ((expanded L M H A).part a) ((expanded L M H D).part a)),
    Solves (project ((expanded L M H A).inclusionInto (expanded L M H D) i) R)
      (fun j => (project (expanded L M H D).inclusion R).app (e j))
  finish : ∀ A : Factors L M, Solves (project (expanded L M H A).inclusion R) e

theorem assemble (s : R.Splitting) (k : ∀ a, InjectiveFibrant (R.obj a))
    (w : ∀ {a b} (f : J.Hom a b), OnImages (L b) (H.part b)
      (fun j => (allLabels _ _).app ((cross Z R f).app (e j)))) :
    Natural L M H e := by
  refine ⟨(seeds L M H).finish s k e (fun f => (w f).whole.all),?_,?_,?_⟩
  · intro A
    apply Parts.between _ _ _ s k e
    intro a b f
    exact ((w f).family (A.closed b) (contains L M H A b)).all
  · intro A D i
    apply Parts.between _ _ _ s k e
    intro a b f
    exact ((w f).between (A.closed b) (D.closed b) (i b)).all
  intro A
  apply Parts.finish _ s k e
  intro a b f
  exact ((w f).finish (A.closed b)).all

end
end WeakUnits.Theta.Positive.PureSite.Extension
