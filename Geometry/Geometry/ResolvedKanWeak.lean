module
public import Geometry.RightKanInvariance
public import Geometry.HomotopicalDerived

@[expose] public section

/-! # Invariance of right extension computed on injective resolutions -/
namespace WeakUnits.Geometry.Sites.SiteKan
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Positive
open Pasting (KanTest)
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W) {F G : PositiveDiagram V}
def weak (W : Wide C) : MorphismProperty (PositiveDiagram W) :=
  fun _ _ f => Extension.objectwise f

theorem weak_iff (f : F ⟶ G) :
    weak V f ↔ ∀ x, Small.weak (f.app x) :=
  ⟨fun h x => (Small.weak_iff _).mpr (h x),fun h x => (Small.weak_iff _).mp (h x)⟩

theorem resolves (F : PositiveDiagram V) : weak V ((Inert.unit V).app F) :=
  (weak_iff _).mpr (Inert.unit_weak F)

theorem change (a : F ⟶ G) (h : weak V a) : weak V ((Inert.resolve V).map a) := by
  intro i K k
  have e := NatTrans.congr_app ((Inert.unit V).naturality a) i
  have d := congrArg extract e
  change extract (a.app i ≫ ((Inert.unit V).app G).app i) =
    extract (((Inert.unit V).app F).app i ≫ ((Inert.resolve V).map a).app i) at d
  rw [extract_comp,extract_comp] at d
  refine KanTest.cancel_left (resolves F i) ?_ k
  rw [← d]
  exact fun {_} t => KanTest.comp (h i) (resolves G i) t

abbrev computed := Inert.resolve V ⋙ Right.standard L

theorem right_weak (a : F ⟶ G) (h : weak V a) : weak W ((computed L).map a) :=
  Right.standard_weak L _ (change a h) (Inert.resolved _) (Inert.resolved _)

theorem restrict_weak {A B : PositiveDiagram W} (a : A ⟶ B) (h : weak W a) :
    weak V ((Right.restrictDiagram L).map a) :=
  fun i => h ((index L).op.obj i)

end
end WeakUnits.Geometry.Sites.SiteKan
