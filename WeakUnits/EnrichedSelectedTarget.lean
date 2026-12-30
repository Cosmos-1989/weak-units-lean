module
public import WeakUnits.EnrichedSelectedComparison

@[expose] public section

/-! # Comparison with the given target and uniqueness through homotopies natural in every shape -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction.Selection
open Theta Theta.Site Theta.Strings Theta.Positive
open Rewriting.Construction (Representative)
open Cells.Native.Globular (Model Arrow Display selected recursive)
open Realization (Pointwise)
open Outer (CompleteSegal)
open Rect.Multi (Top)
open Theta.Direct (Interval)
open Extraction (enriched)
noncomputable section
variable {X : Pre (theta 4)} (c : CompleteSegal X) (t : Top X)
variable (j : Transform ((strict c t).val.real .unit) X)
    (f : Transform (stages c t).obj X) (g : Transform X (stages c t).obj)

abbrev leg := (into (strict c t)).send.thenMap (stages c t).compare

theorem leg_weak : Pointwise (leg c t) :=
  fun a => (into_weak c t a).comp ((stages c t).weak a)

structure Represents : Prop where
  first : Pointwise j
  forward : Pointwise f
  backward : Pointwise g
  triangle : Interval ((leg c t).thenMap f) j
  left : Interval (f.thenMap g) (Transform.id _)
  right : Interval (g.thenMap f) (Transform.id _)
  unique : ∀ f' : Transform (stages c t).obj X, Interval ((leg c t).thenMap f') j → Interval f' f

theorem represents (h : Pointwise j) :
    ∃ f : Transform (stages c t).obj X, ∃ g, Represents c t j f g := by
  obtain ⟨f,v,d,_,g,a,b⟩ := Globular.Replacement.Chosen.comparison_to (stages c t) c
    (extend c t j) (comparison c t j h)
  have e : Related ((leg c t).thenMap f) j := by
    have w := d.pre (into (strict c t)).send
    rw [restrict] at w
    exact w
  have k : InjectiveFibrant X := c.fibrant.injective
  have l : InjectiveFibrant (stages c t).obj := (stages c t).complete.fibrant.injective
  refine ⟨f,g,h,v,?_,Theta.Direct.Interval.of_related k e,
    Theta.Direct.Interval.of_related l a,Theta.Direct.Interval.of_related k b,?_⟩
  · intro r
    exact ⟨f.val r,Rect.Direct.component (p := g.thenMap f) (q := Transform.id _) b r,
      Rect.Direct.component (p := f.thenMap g) (q := Transform.id _) a r⟩
  intro f' z
  exact Theta.Direct.Interval.of_related k
    ((Entire.into_equiv (leg_weak c t) k).one ((Theta.Direct.Interval.related z).trans e.symm))

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction.Selection
