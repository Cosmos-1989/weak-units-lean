module
public import Geometry.PresheafComponents
public import WeakUnits.SpanIdentity

@[expose] public section

/-! # Invariance of maps out of a simplicial presheaf under paths of natural transformations -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site SSet
variable {I : Theta.Cat} {A B C D : Full I}

open Positive.Outer.Action (first time)
open Pasting.Track (maximum max_zero max_one)

namespace Vertical

abbrev cylinder (A : Full I) := simplicial ((read A).tensor (Pasting.simplex 1))

def projection (A : Full I) : cylinder A ⟶ A := maps _ _ (first (read A))

def endpoint (A : Full I) (i : Fin 2) : A ⟶ cylinder A := maps _ _ (time (read A) i)

theorem round (A : Full I) (i : Fin 2) : endpoint A i ≫ projection A = 𝟙 A :=
  read_injective rfl

def contraction (X : Pre I) :
    let Z := X.tensor (Pasting.simplex 1)
    (Z.maps Z).obj 1 :=
  ⟨fun _ => ⟨fun t => (t.1.1,maximum t.1.2 t.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem inverse (A : Full I) : Inverse (projection A) (endpoint A 1) := by
  refine ⟨?_,congrArg component (round _ _)⟩
  apply same.mpr
  symm
  apply Quotient.sound
  apply Components.Path.step
  exact ⟨contraction (read A),Transform.ext fun _ _ t => Prod.ext rfl (max_zero t.1.2),
    Transform.ext fun _ _ t => Prod.ext rfl (max_one t.1.2)⟩

def equivalences (I : Theta.Cat) : MorphismProperty (Full I) :=
  (MorphismProperty.isomorphisms _).inverseImage (project I)

theorem projects (I : Theta.Cat) : (equivalences I).IsInvertedBy (project I) := fun _ _ _ h => h

universe w z
variable {T : Type w} [Category.{z} T] (F : Full I ⥤ T) (h : (equivalences I).IsInvertedBy F)

include h in
theorem ends (A : Full I) : F.map (endpoint A 0) = F.map (endpoint A 1) := by
  have : IsIso (F.map (projection A)) := h _ ((project_iso _).mpr ⟨_,inverse A⟩)
  apply (cancel_mono (F.map (projection A))).mp
  rw [← F.map_comp,← F.map_comp,round,round]

include h in
theorem descends {f g : A ⟶ B} (e : (project I).map f = (project I).map g) :
    F.map f = F.map g := by
  let X := (read A).maps (read B)
  have u {x y : X.obj 0} (p : Components.Path X.edges x y) :
      F.map (maps A B (Transform.forget x)) = F.map (maps A B (Transform.forget y)) := by
    induction p with
    | step l =>
      obtain ⟨q,rfl,rfl⟩ := l
      let r : cylinder A ⟶ B := maps _ _ q
      change F.map (endpoint A 0 ≫ r) = F.map (endpoint A 1 ≫ r)
      rw [F.map_comp,F.map_comp,ends F h]
    | rev _ ih => exact ih.symm
    | concat _ _ ih jh => exact ih.trans jh
  exact u (Quotient.exact (same.mp e))

end Vertical
end
end WeakUnits.Geometry.Sites
