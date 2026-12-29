module
public import Geometry.TupleObjectPaths

@[expose] public section

/-! # Transport over the chosen row along any family of connected object labels -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Presented (fibrantDiagrams)
variable {I : Theta.Cat}
namespace ObjectPaths
open Prolong.Full.InnerIndex (lane)
open Pasting.Arc (atEnd)
variable {m : ℕ} (Y : Full (delta I)) (a b : Tuple.Points (read Y) m)

theorem terminal_fibrant (I : Theta.Cat) : Fibrant (⊤_ (Full I)) := by
  intro G H u _ _ _
  exact ⟨terminal.from H,Subsingleton.elim _ _⟩

theorem equivalent (h : Fibrant Y)
    (e : ∀ j, (objects Y).cls (a j) = (objects Y).cls (b j)) :
    ∃ q : fibre Y a ⟶ fibre Y b, pointwise I q ∧ (∃ r, Inverse q r) ∧
      component (q ≫ includeFibre Y b) = component (includeFibre Y a) :=
  Transport.same_base (strict Y a) (strict Y b) (vertices_fibrant Y m h)
    (terminal_fibrant I) (same_tuple Y a b h e) (input Y m h).2.2

theorem transfer {A B X Z : Full I} {u : A ⟶ X} {v : B ⟶ Z} {q : A ⟶ B}
    (l : ∃ s, Inverse u s) (r : ∃ s, Inverse v s) (w : ∃ s, Inverse q s) :
    ∃ f : X ⟶ Z, pointwise I f ∧ (∃ s, Inverse f s) ∧ component (u ≫ f) = component (q ≫ v) := by
  let L := project I
  have iu : IsIso (L.map u) := (project_iso _).mpr l
  have iv : IsIso (L.map v) := (project_iso _).mpr r
  have iq : IsIso (L.map q) := (project_iso _).mpr w
  obtain ⟨f,e⟩ := L.map_surjective (X := X) (Y := Z) (inv (L.map u) ≫ L.map q ≫ L.map v)
  have hf : IsIso (L.map f) := by rw [e]; infer_instance
  obtain ⟨s,g⟩ := (project_iso _).mp hf
  refine ⟨f,g.pointwise,⟨s,g⟩,?_⟩
  change L.map (u ≫ f) = L.map (q ≫ v)
  rw [L.map_comp,e,IsIso.hom_inv_id_assoc,L.map_comp]

end ObjectPaths
end
end WeakUnits.Geometry.Sites.InnerTuples
