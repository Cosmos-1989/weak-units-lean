module
public import WeakUnits.PureWordComparison

@[expose] public section

/-! # Relative comparison for all nonempty walks and every family closed under proper subintervals -/
namespace WeakUnits.Rewriting.Incidence
open Theta Theta.Site Theta.Collapse Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term Interval
noncomputable section
variable {E : Type} (G : Incidence E)

namespace Pure

abbrev core : Part (nerve G) := sections (Length.short (L := G.length)).closed

theorem words : Term.Closed (P := nerve G) (fun _ => True) := fun _ _ _ _ => trivial

theorem whole : sections (words G) = full (nerve G) := by
  apply Part.ext
  intro a t
  cases a with
  | none => cases t
  | some a => exact ⟨fun _ => trivial,fun _ => ⟨(fun e => nomatch e),fun _ => trivial⟩⟩

theorem on_core {a} (s : (nerve G).obj a) :
    (core G).has s ↔ (skeletonOf (nerve G)).has s ∨
      ∃ t : ¬ low 1 a, ∃ i, total (P := nerve G) t s = letter G i := by
  constructor
  · intro h
    by_cases k : low 1 a
    · exact .inl ((on_skeleton s).mpr ⟨h.1,k⟩)
    exact .inr ⟨k,(generator_iff G _).mp (h.2 k)⟩
  rintro (h|⟨k,e⟩)
  · exact ⟨h.1,fun t => (h.2 t).elim⟩
  exact ⟨Term.real k,fun _ => (generator_iff G _).mpr e⟩

theorem on_all {Y : Pre (siteCat 1)} (k : SegalFibrant (system 1) Y)
    (e : Fin 2 → (space (full (nerve G)) Y).obj 0) :
    PathRestriction.All (select Y (top (core G))) e := by
  have h (B : Part (nerve G)) (j : B = sections (words G))
      (i : Below (core G) B) (u : Fin 2 → (space B Y).obj 0) :
      PathRestriction.All (select Y i) u := by
    subst B
    exact relative (words G) (fun _ _ => trivial) k u
  exact h _ (whole G).symm _ e

variable {T : Pre (theta 4)} {R : Pre (siteCat 4)}

theorem relative_comparison₁ (u : Presents T R) (k : Outer.CompleteSegal T) (v : Rect.Multi.Top T)
    (e : Fin 2 → (space (full (nerve G)) (Presents.lower₁ R)).obj 0)
    (g : (space (core G) (Presents.lower₁ R)).obj 1)
    (h : ∀ j, (select (Presents.lower₁ R) (top (core G))).app (e j) = Pasting.Arc.atEnd g j) :
    Pasting.Fillers.Acyclic (Indexed.Extensions
      (select (Presents.lower₁ R) (top (core G))) e g) := by
  intro L W
  exact on_all G (u.degree₁ k v).fibrant e g h W

end Pure
end
end WeakUnits.Rewriting.Incidence
