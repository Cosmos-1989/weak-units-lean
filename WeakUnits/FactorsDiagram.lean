module
public import WeakUnits.FinishDiagram
public import WeakUnits.NestedFamilies
public import WeakUnits.IndexedAction

@[expose] public section

/-! # Stable families of terms and their natural path problems -/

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

/-- An arbitrary family of terms at each object of the index category.
Every direct factor belongs, and transition maps preserve membership. -/
structure Factors where
  has : ∀ a, Alphabet.Word (N a) → Prop
  closed : ∀ a, Closed (has a)
  stable : ∀ {a b} (f : J.Hom a b) {x}, has b x → has a ((M.res f).app x)

namespace Factors
variable {L M} (F : Factors L M)

/-- Add all presentations of the chosen words to the original diagram
of generators. Stability on words suffices for stability on sections. -/
def domain : Parts M.total where
  part a := (L a).core.union (sections (F.closed a))
  stable := by
    intro a b x f t h
    rcases h with u|u
    · exact .inl (M.stable f u)
    exact .inr ⟨u.1,fun k => (congrArg (F.has a)
      (Term.natural_total (M.res f) k t)).mp (F.stable f (u.2 k))⟩

theorem base (a) : Below (M.parts.part a) (F.domain.part a) := Part.left _ _

def Includes (D : Factors L M) : Prop := ∀ a, Below (F.domain.part a) (D.domain.part a)

theorem includes {D : Factors L M} (u : ∀ a x, F.has a x → D.has a x) : F.Includes D := by
  intro a x t h
  rcases h with l|r
  · exact .inl l
  exact .inr ⟨r.1,fun k => u a _ (r.2 k)⟩

end Factors

variable (e : Fin 2 → (maps M.total Z).obj 0)

structure Comparison : Prop where
  whole : Solves (project M.embed Z) e
  family : ∀ F : Factors L M, Solves (project (M.parts.inclusionInto F.domain F.base) Z)
    (fun j => (project F.domain.inclusion Z).app (e j))
  between : ∀ (F D : Factors L M) (i : F.Includes D),
    Solves (project (F.domain.inclusionInto D.domain i) Z)
      (fun j => (project D.domain.inclusion Z).app (e j))
  finish : ∀ F : Factors L M, Solves (project F.domain.inclusion Z) e

end Action
end
end WeakUnits.Theta.Indexed
