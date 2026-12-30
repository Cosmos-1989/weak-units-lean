module
public import Geometry.OuterUnitRecognition

@[expose] public section

/-! # A map preserves weak units precisely when the component maps define ordinary functors -/
namespace WeakUnits.Geometry.Units.Local
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Cells Cells.Native Cells.Native.Tower Cells.Native.Tower.Coord
open Cells.Native.Tower.Tensor
open Categories (Base weak)
open Sites (simplicial transform pointwise_fibrant)
open Sites.Presented (completeTheta allTheta)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open WeakUnits.Geometry.Localization (quasi quasiUnit intoHo exact_marks iso_edge saturated_presheaves)
variable {n : ℕ} {M N : Pre (theta n)}
variable {B : Type} {d w : ℕ} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
open Coherent (H)
open Coherent.Classes (category induced product identity)
open ComponentsOfSpace (labels homeomorphism)
variable {C : Type} {T : Signature C d w} {A' : Layer T}
    {f : FaceMap S T} {F : Step f A A'} {V : Tower w A'.next n}
    {p : Strict F.next U V}
    (r : (step h A U).Recursive) (e : p.Marked)
    (s : (step h A' V).Recursive)
open Coherent.Classes (action markedOne)
open Coherent (image)

def homAction (a : B) (i j : A.X a) (u : (⟨i⟩ : Trunc r a) ⟶ ⟨j⟩) :
    (⟨F.val a i⟩ : Trunc s (f.map a)) ⟶ ⟨F.val a j⟩ :=
  action e u

def Underlying (a : B) (G : Trunc r a ⥤ Trunc s (f.map a)) : Prop :=
  ∃ z : ∀ i : A.X a, G.obj ⟨i⟩ = ⟨F.val a i⟩,
    ∀ i j : A.X a, ∀ u : (⟨i⟩ : Trunc r a) ⟶ ⟨j⟩,
      homAction r e s a i j u = eqToHom (z i).symm ≫ G.map u ≫ eqToHom (z j)

theorem acts_iff :
    (Strict.step (h := h) F p).Marked ↔
      ∀ a, ∃ G : Trunc r a ⥤ Trunc s (f.map a), Underlying r e s a G := by
  constructor
  · intro m a
    refine ⟨ordinary r m s a,fun _ => rfl,?_⟩
    intro i j u
    change homAction r e s a i j u = 𝟙 _ ≫ homAction r e s a i j u ≫ 𝟙 _
    rw [Category.id_comp,Category.comp_id]
  intro t
  apply (outer_marks r e s).mpr
  intro a x
  apply (iso_image r e s a x).mpr
  obtain ⟨G,z,c⟩ := t a
  have v := c x x (𝟙 _)
  rw [G.map_id,Category.id_comp,eqToHom_trans] at v
  exact v

theorem unique_action (a : B) {G H : Trunc r a ⥤ Trunc s (f.map a)}
    (v : Underlying r e s a G) (w : Underlying r e s a H) : G = H := by
  obtain ⟨b,c⟩ := v
  obtain ⟨d,l⟩ := w
  refine CategoryTheory.Functor.ext (fun i => (b i.val).trans (d i.val).symm) ?_
  rintro ⟨x⟩ ⟨y⟩ u
  have t := (c x y u).symm.trans (l x y u)
  simpa only [Category.assoc,eqToHom_trans_assoc,eqToHom_trans,eqToHom_refl,
    Category.id_comp,Category.comp_id] using
    congrArg (fun f => eqToHom (b x) ≫ f ≫ eqToHom (b y).symm) t

end
end WeakUnits.Geometry.Units.Local
