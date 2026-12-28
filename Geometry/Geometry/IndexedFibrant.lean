module
public import Geometry.IndexedPresheaves

@[expose] public section

/-! # The injective lifting test for an entire diagram of presheaves -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

def Fibrant (T : J ⥤ Full I) : Prop :=
  ∀ {A B : J ⥤ Full I} (i : A ⟶ B), Mono i → (∀ x, pointwise I (i.app x)) →
    ∀ f : A ⟶ T, ∃ g : B ⟶ T, i ≫ g = f

variable {T : J ⥤ Full I}

theorem toIndexed (h : Fibrant T) : Theta.Indexed.Injective (parse T) := by
  intro R S i m v f
  have a : Mono (writeMap i) := (NatTrans.mono_iff_mono_app _).mpr fun x =>
    (Sites.mono_iff _).mpr (m x)
  have w (x) : pointwise I ((writeMap i).app x) :=
    (Sites.pointwise_iff _).mpr fun t =>
      (Pasting.weakMap_iff _).mpr (Pasting.KanTest.of_extension (m x t) (v x t))
  obtain ⟨g,k⟩ := h _ a w (fromWritten R T f)
  refine ⟨(fromWritten S T).symm g,?_⟩
  intro x t n z
  exact congrArg (fun q : simplicial (R.obj x) ⟶ T.obj x => ((readMap q).val t).app (m := n) z) (NatTrans.congr_app k x)

def toMap {A B : J ⥤ Full I} (p : Change (parse A) (parse B)) : A ⟶ B where
  app x := Sites.maps _ _ (p.val x)
  naturality _ _ i := read_injective (Transform.ext fun _ _ z => p.natural i z)

theorem ofIndexed (h : Theta.Indexed.Injective (parse T)) : Fibrant T := by
  intro A B i m w f
  have a := fun x => (Sites.mono_iff (i.app x)).mp ((NatTrans.mono_iff_mono_app _).mp m x)
  have v (x : J) (t : I.Obj) : VerticalTest ((readMap (i.app x)).val t) := Pasting.KanTest.vertical
    ((Pasting.weakMap_iff _).mp ((Sites.pointwise_iff _).mp (w x) t)) (a x t)
  obtain ⟨g,k⟩ := h (parseMap i) a v (parseMap f)
  exact ⟨toMap g,NatTrans.ext (funext fun x => read_injective (Transform.ext (k x)))⟩

theorem fibrant_iff : Fibrant T ↔ Theta.Indexed.Injective (parse T) :=
  ⟨toIndexed,ofIndexed⟩

end
end WeakUnits.Geometry.Sites.Diagrams
