module
public import Geometry.PureDiagramArrows
public import Geometry.PositiveIndices

@[expose] public section

/-! # Restriction to the real shapes is right adjoint to extension by the empty set -/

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

variable {A B : J ⥤ PositiveDiagram W}

def intoRestriction (p : Change (extend A) R) : A ⟶ restrictIndex R where
  app x := positiveHom _ _ (Augmented.forgetMap (p.val x))
  naturality _ _ f := (positiveHom _ _).symm.injective
    (Mor.ext fun u _ z => p.natural (x := some u) f z)

def outOfExtension (p : A ⟶ restrictIndex R) : Change (extend A) R where
  val x := Augmented.out (readPositiveMap (p.app x))
  natural := by
    rintro a b (_|t) n f s
    · cases s
    exact congrArg (fun u : A.obj b ⟶ (restrictIndex R).obj a =>
      ((readPositiveMap u).val t).app (m := n) s) (p.naturality f)

def extensionHom (A : J ⥤ PositiveDiagram W) (R : Target (Index J) (Augmented.cat W)) :
    Change (extend A) R ≃ (A ⟶ restrictIndex R) where
  toFun := intoRestriction
  invFun := outOfExtension
  left_inv p := by
    apply change_ext
    funext x
    apply Transform.ext
    rintro (_|t) n s
    · cases s
    rfl
  right_inv p := NatTrans.ext (funext fun _ =>
    (positiveHom _ _).symm.injective (Mor.ext fun _ _ _ => rfl))

def extendMap (p : A ⟶ B) : Change (extend A) (extend B) where
  val x := Augmented.map (readPositiveMap (p.app x))
  natural := by
    rintro a b (_|t) n f s
    · cases s
    exact congrArg (fun u : A.obj b ⟶ B.obj a =>
      ((readPositiveMap u).val t).app (m := n) s) (p.naturality f)

theorem extend_mono (i : A ⟶ B) [m : Mono i] (x : J) (t : (Augmented.cat W).Obj) (n : ℕ) :
    Function.Injective (@(((extendMap i).val x).val t).app n) := by
  cases t with
  | none => exact Function.injective_id
  | some t =>
    have h := (NatTrans.mono_iff_mono_app _).mp m x
    have g := (NatTrans.mono_iff_mono_app _).mp h (op t)
    exact (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp g (op ⦋n⦌))

end
end WeakUnits.Geometry.Sites.Diagrams
