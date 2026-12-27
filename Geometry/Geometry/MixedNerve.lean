module
public import Geometry.NerveCodes
public import Geometry.LeadingIsomorphism

@[expose] public section

/-! # Nerve maps from locally small categories to small categories of the same object universe -/

namespace WeakUnits.Geometry.NerveCodes
open CategoryTheory Opposite SSet
open scoped Simplicial
noncomputable section
universe u
variable {X Y : SSet.{u}} {E : Type u} [SmallCategory E]

open SSet.HomotopyCategory (homMk mk)

variable {A : Type u} [Category.{0} A]

/-- The source morphisms may live in a smaller universe. -/
def onNerve (F : A ⥤ E) : nerve A ⟶ nerve E where
  app _ := ↾fun X ↦ (F.mapComposableArrows _).obj X

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem on_edge (F : A ⥤ E) {x y} (f : x ⟶ y) :
    (onNerve F).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ (F.map f) :=
  ComposableArrows.ext₁ rfl rfl (by simp [onNerve])

theorem onNerve_injective : Function.Injective (@onNerve E _ A _) := by
  intro F G h
  refine Functor.hext (fun x => congrArg (fun t : nerve A ⟶ nerve E =>
    nerveEquiv (t.app (op ⦋0⦌) (nerveEquiv.symm x))) h) ?_
  intro x y f
  have e : ComposableArrows.mk₁ (F.map f) = ComposableArrows.mk₁ (G.map f) := by
    rw [← on_edge,← on_edge,h]
  have d : ∀ s t : ComposableArrows E 1, s = t →
      HEq (s.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
        (t.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) := by
    intro s t r
    cases r
    rfl
  exact d _ _ e

universe v w
def realize {B : Type w} [Category.{v} B] {K : SSet.{max w v}} (g : nerve B ⟶ K) :
    B ⥤ K.HomotopyCategory where
  obj x := mk (g.app (op ⦋0⦌) (nerveEquiv.symm x))
  map f := homMk ((nerve.edgeMk f).map g)
  map_id x := by
    rw [nerve.edgeMk_id]
    exact (congrArg homMk (SSet.Edge.map_id (nerveEquiv.symm x) g)).trans
      (SSet.HomotopyCategory.homMk_id _)
  map_comp f k := by
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff f k (f ≫ k)).mpr rfl
    exact (SSet.HomotopyCategory.homMk_comp_homMk (t.map g)).symm

theorem on_comp (g : nerve A ⟶ X) (F : X.HomotopyCategory ⥤ E) :
    g ≫ codes X E F = onNerve (realize g ⋙ F) := by
  apply (truncEquiv _ _).injective
  rw [truncEquiv_apply,truncEquiv_apply]
  apply SSet.Truncated.IsStrictSegal.hom_ext
  intro s
  obtain ⟨x,y,f,rfl⟩ := ComposableArrows.mk₁_surjective s
  exact (code_edge F ((nerve.edgeMk f).map g)).trans (on_edge (realize g ⋙ F) f).symm

theorem nerve_iso {a b : E} (f : a ⟶ b) [IsIso f] :
    Joyal.IsoEdge (X := nerve E) (ComposableArrows.mk₁ f) := by
  apply (Joyal.isIso_iff (nerve.edgeMk f)).mp
  change IsIso ((realize (B := E) (𝟙 (nerve E))).map f)
  infer_instance

end
end WeakUnits.Geometry.NerveCodes
