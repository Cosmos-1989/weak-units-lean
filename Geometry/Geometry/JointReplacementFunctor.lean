module
public import Geometry.PositiveReplacement

@[expose] public section

/-! # Functoriality of replacement and its natural monomorphism on the pure site -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Theta.Positive
variable {W : Wide I} {R S : Target (Index J) (Augmented.cat W)}
    {T : J ⥤ PositiveDiagram W}

open Theta.Indexed.JointSite (bundle view rows atPair)

variable {A B D : J ⥤ PositiveDiagram W}

def packedMap (f : A ⟶ B) : Transform (packed A) (packed B) :=
  Theta.Indexed.JointSite.transform (extendMap f)

theorem packed_id (A : J ⥤ PositiveDiagram W) :
    packedMap (𝟙 A) = Transform.id _ := by
  apply Transform.ext
  rintro (_|⟨x,(_|t)⟩) n s
  · cases s
  · cases s
  rfl

theorem packed_comp (f : A ⟶ B) (g : B ⟶ D) :
    packedMap (f ≫ g) = (packedMap f).thenMap (packedMap g) := by
  apply Transform.ext
  rintro (_|⟨x,(_|t)⟩) n s
  · cases s
  · cases s
  rfl

def replacementMap (f : A ⟶ B) : replacement A ⟶ replacement B :=
  restrictMap (Theta.Indexed.JointSite.restrict (Row.fibrantMap (packedMap f)))

def replace (J : Type) [Category.{0} J] (W : Wide I) :
    (J ⥤ PositiveDiagram W) ⥤ (J ⥤ PositiveDiagram W) where
  obj := replacement
  map := replacementMap
  map_id A := by
    unfold replacementMap
    rw [packed_id,Row.fibrant_id]
    exact NatTrans.ext (funext fun _ => (positiveHom _ _).symm.injective (Mor.ext fun _ _ _ => rfl))
  map_comp f g := by
    unfold replacementMap
    rw [packed_comp,Row.fibrant_comp]
    exact NatTrans.ext (funext fun _ => (positiveHom _ _).symm.injective (Mor.ext fun _ _ _ => rfl))

def insert (J : Type) [Category.{0} J] (W : Wide I) : 𝟭 _ ⟶ replace J W where
  app A := unit A
  naturality A B f := by
    apply NatTrans.ext
    funext x
    apply (positiveHom _ _).symm.injective
    apply Mor.ext
    intro t n s
    exact congrArg (fun p : Transform (packed A) (Row.fibrantModel (packed B)) =>
      (p.val (atPair x (some t))).app (m := n) s) (Row.replace_natural (packedMap f)).symm

theorem insert_mono (J : Type) [Category.{0} J] (W : Wide I) : Mono (insert J W) :=
  (NatTrans.mono_iff_mono_app _).mpr unit_mono

end
end WeakUnits.Geometry.Sites.Diagrams
