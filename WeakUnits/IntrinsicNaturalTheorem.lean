module
public import WeakUnits.NaturalFreeTowers

@[expose] public section

/-! # Lemma 12.1 for arbitrary diagrams of universal nonunital extensions -/
namespace WeakUnits.Theta.Indexed.Computads
open Site Ordinary Positive Positive.PureSite
open Positive.PureSite.Term (Cell Closed sections AtomicFamily)
open Positive.PureSite.Extension
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.Diagram
open CellLevel Bundle Adjoin
open Site.PathRestriction (Solves)
noncomputable section
variable {n : Nat} {J : Category.{0,0}} {L : CellLevel n} {P : J.Obj → Four.{0}}
    {X : SetPre (siteCat n)} {V : Pre (siteCat n)} {Y : SetPre (siteCat 4)}
    {U : Source J (siteCat n)} {Z : Source J (siteCat 4)}
    {R : Indexed.Target J (siteCat 4)}

def OnDiagrams (B : Sides R) : Prop :=
  (∀ {O : J.Obj → Type} (E : ∀ a, Adjoin at₁ (onObjectsOnly (O a)))
    {M : StrictAction (J := J) (fun a => (E a).out)}
    (d : Indexed.Span B M) (h : Preserves E M),
    (edges E R M h).Natural (legEnds d)) ∧
  (∀ {O : J.Obj → Type} (E : ∀ a, Adjoin at₁ (onObjectsOnly (O a)))
    (F : ∀ a, Adjoin at₂ (E a).out)
    {M : StrictAction (J := J) (fun a => (F a).out)}
    (d : Indexed.Span B M) (h : Preserves F M),
    (faces E F R M h).Natural (legEnds d)) ∧
  (∀ {O : J.Obj → Type} (E : ∀ a, Adjoin at₁ (onObjectsOnly (O a)))
    (F : ∀ a, Adjoin at₂ (E a).out) (G : ∀ a, Adjoin at₃ (F a).out)
    {M : StrictAction (J := J) (fun a => (G a).out)}
    (d : Indexed.Span B M) (h : Preserves G M),
    (solids E F G R M h).Natural (legEnds d))

theorem lemma_12_1 (B : Sides R) {W : J.Obj → Pre (theta 4)}
    (p : ∀ a, Presents (W a) (R.obj a)) (k : ∀ a, Outer.CompleteSegal (W a))
    (z : ∀ a, Rect.Multi.Top (W a)) (i : Indexed.Injective R)
    (c : ∀ j a, PureRows.Comparison (p a) ((B.labelled j).mark a)) : OnDiagrams B := by
  have h (a) := theorem_11_2 (C := fun j => B.obj j a) (fun j => (B.labelled j).mark a)
    (p a) (k a) (z a) (fun j => c j a)
  have r (a) : InjectiveFibrant (R.obj a) := (p a).fibrant
  refine ⟨?_,?_,?_⟩
  · intro O E M d t
    exact natural_edges E i r h d t
  · intro O E F M d t
    exact natural_faces E F i r h d t
  intro O E F G M d t
  exact natural_solids E F G i r h d t

end
end WeakUnits.Theta.Indexed.Computads
