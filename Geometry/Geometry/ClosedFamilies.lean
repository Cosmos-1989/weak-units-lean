module
public import Geometry.RelativePaths
public import WeakUnits.FactorsDiagram

@[expose] public section

/-! # Closed families of terms and strictly natural paths on diagrams -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Cells Cells.Native Cells.Native.Diagram
open Theta.Positive.PureSite.Term (Closed sections)

namespace RelativePaths

variable {n : ℕ}

section
variable {N : System initial.{0} (site n)} {E : Type} (L : Alphabet N E)
    {Z : Pre (siteCat n)} (e : Fin 2 → (Theta.Site.space (full (pureNerve N)) Z).obj 0)

structure ClosedFamilies : Prop where
  whole : Result (select Z (top L.core)) e
  family : ∀ {D : Alphabet.Word N → Prop} (d : Closed D),
    Result (select Z (L.core.left (sections d)))
      (fun j => (select Z (top (L.core.union (sections d)))).app (e j))
  between : ∀ {D F : Alphabet.Word N → Prop} (d : Closed D) (f : Closed F)
    (i : Below (L.core.union (sections d)) (L.core.union (sections f))),
    Result (select Z i) (fun j => (select Z (top (L.core.union (sections f)))).app (e j))
  finish : ∀ {D : Alphabet.Word N → Prop} (d : Closed D),
    Result (select Z (top (L.core.union (sections d)))) e

theorem closed {L : Alphabet N E} {e : Fin 2 → (Theta.Site.space (full (pureNerve N)) Z).obj 0}
    (w : L.Comparison e) : ClosedFamilies L e :=
  ⟨realize_solutions w.whole,fun d => realize_solutions (w.family d),
    fun d f i => realize_solutions (w.between d f i),fun d => realize_solutions (w.finish d)⟩
end

section
open Theta.Indexed
open Theta.Indexed.Action (Factors)

variable {J : Ordinary.Category.{0,0}} {N : J.Obj → System initial.{0} (site n)}
    {E : J.Obj → Type} (L : ∀ a, Alphabet (N a) (E a))
    (M : Theta.Indexed.Action J (fun a => pureNerve (N a)) (fun a => (L a).core))
    {Z : Theta.Indexed.Target J (siteCat n)} (e : Fin 2 → (Theta.Indexed.maps M.total Z).obj 0)

structure StableFamilies : Prop where
  whole : Result (project M.embed Z) e
  family : ∀ F : Factors L M, Result (project (M.parts.inclusionInto F.domain F.base) Z)
    (fun j => (project F.domain.inclusion Z).app (e j))
  between : ∀ (F D : Factors L M) (i : F.Includes D),
    Result (project (F.domain.inclusionInto D.domain i) Z)
      (fun j => (project D.domain.inclusion Z).app (e j))
  finish : ∀ F : Factors L M, Result (project F.domain.inclusion Z) e

theorem stable (w : Theta.Indexed.Action.Comparison L M e) : StableFamilies L M e :=
  ⟨realize_solutions w.whole,fun d => realize_solutions (w.family d),
    fun d f i => realize_solutions (w.between d f i),fun d => realize_solutions (w.finish d)⟩
end

end RelativePaths

end
end WeakUnits.Geometry
