module
public import Geometry.IntrinsicDiagramPrisms

@[expose] public section

/-! # The three degrees of the universal diagram comparison on actual natural transformations -/
namespace WeakUnits.Geometry.Sites.Diagrams.Families.Universal
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Source Parts StrictAction Sides)
open Theta.Indexed.Computads Theta.Indexed.CellLevel
open Theta.Positive.PureSite.Extension
open Cells Cells.Native Cells.Native.Levels
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure} {Z : Source (Index J) (siteCat 4)}

def OnSpan {D : J → Four.{0}} {M : StrictAction (J := Index J) D}
    {B : Sides (extend T)} (d : Theta.Indexed.Span (J := Index J) B M)
    (q : TestDiagram (Theta.Indexed.View.height₄.source M)) : Prop :=
  Stable (J := J) q (composites d)

def OnFree (B : Sides (extend T)) : Prop :=
  (∀ {O : J → Type} (E : ∀ a, Adjoin at₁ (onObjectsOnly (O a)))
    {M : StrictAction (J := Index J) (fun a => (E a).out)}
    (d : Indexed.Span (J := Index J) B M) (h : Indexed.Computads.Preserves (J := Index J) E M),
    OnSpan (T := T) (B := B) (M := M) d (edges (J := Index J) E (extend T) M h)) ∧
  (∀ {O : J → Type} (E : ∀ a, Adjoin at₁ (onObjectsOnly (O a)))
    (F : ∀ a, Adjoin at₂ (E a).out)
    {M : StrictAction (J := Index J) (fun a => (F a).out)}
    (d : Indexed.Span (J := Index J) B M) (h : Indexed.Computads.Preserves (J := Index J) F M),
    OnSpan (T := T) (B := B) (M := M) d (faces (J := Index J) E F (extend T) M h)) ∧
  (∀ {O : J → Type} (E : ∀ a, Adjoin at₁ (onObjectsOnly (O a)))
    (F : ∀ a, Adjoin at₂ (E a).out) (G : ∀ a, Adjoin at₃ (F a).out)
    {M : StrictAction (J := Index J) (fun a => (G a).out)}
    (d : Indexed.Span (J := Index J) B M) (h : Indexed.Computads.Preserves (J := Index J) G M),
    OnSpan (T := T) (B := B) (M := M) d (solids (J := Index J) E F G (extend T) M h))

theorem of_towers {B : Sides (extend T)} (w : OnDiagrams (J := Index J) B) : OnFree (T := T) B := by
  obtain ⟨a,b,c⟩ := w
  refine ⟨?_,?_,?_⟩
  · intro O E M d h
    unfold OnSpan
    rw [← funext (atLeg (J := J) d)]
    exact stable _ (noFormal (J := J) M) (legEnds d) (a E d h)
  · intro O E F M d h
    unfold OnSpan
    rw [← funext (atLeg (J := J) d)]
    exact stable _ (noFormal (J := J) M) (legEnds d) (b E F d h)
  intro O E F G M d h
  unfold OnSpan
  rw [← funext (atLeg (J := J) d)]
  exact stable _ (noFormal (J := J) M) (legEnds d) (c E F G d h)

end
end WeakUnits.Geometry.Sites.Diagrams.Families.Universal
