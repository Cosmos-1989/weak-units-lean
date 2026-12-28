module
public import Geometry.LocalizationPrism

@[expose] public section

/-! # A directed contraction of the localized nerve, fixed at a terminal vertex -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D : Relative.{1,0}} {T K : SSet.{1}}
open Rezk.Kan hiding pre post
open Joyal.Prism (atPoint endAt)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

open Limits
open CategoryTheory (nerve nerveMap nerveEquiv)

/-- The endpoint constraints and the value on the terminal object hold strictly. -/
structure TerminalPrism (X : SSet.{1}) (t : X _⦋0⦌) where
  move : Δ[1] ⊗ X ⟶ X
  start : endAt X 0 ≫ move = 𝟙 X
  finish : endAt X 1 ≫ move = SSet.const t
  fixed : atPoint move t = X.σ 0 t

variable {A : Type 1} [Category.{0} A] {t : A}

def terminalChange (h : IsTerminal t) : 𝟭 A ⟶ (Functor.const A).obj t where
  app x := h.from x
  naturality _ _ _ := h.hom_ext _ _

theorem terminal_map (t : A) :
    nerveMap ((Functor.const A).obj t) = SSet.const (Y := nerve A) (nerveEquiv.symm t) := by
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro z
  refine Functor.hext (fun _ => rfl) ?_
  intro i j f
  rfl

def terminalNerve (h : IsTerminal t) : TerminalPrism (nerve A) (nerveEquiv.symm t) where
  move := cylinderMap (terminalChange h)
  start := (cylinder_start _).trans rfl
  finish := (cylinder_end _).trans (terminal_map t)
  fixed := by
    rw [cylinder_arrow,CategoryTheory.nerve.σ_zero_nerveEquiv_symm]
    exact congrArg ComposableArrows.mk₁ (h.hom_ext _ _)

theorem extend_contraction {t : (original C) _⦋0⦌} (k : TerminalPrism (original C) t) :
    Nonempty (TerminalPrism (quasi C) ((quasiUnit C).app _ t)) := by
  let _ := isQuasi C
  obtain ⟨v,l,r,e⟩ := extend_prism (C := C) (𝟙 (quasi C))
    (SSet.const (Y := quasi C) ((quasiUnit C).app _ t)) (k.move ≫ quasiUnit C)
    (by rw [← Category.assoc,k.start,Category.id_comp,Category.comp_id])
    (by rw [← Category.assoc,k.finish,SSet.const_comp,SSet.comp_const])
  refine ⟨⟨v,l,r,?_⟩⟩
  rw [atPoint_precise,e]
  exact (congrArg ((quasiUnit C).app (op ⦋1⦌)) k.fixed).trans
    (SSet.σ_naturality_apply (quasiUnit C) 0 t)

theorem localized_contraction {t : Base C} (h : IsTerminal t) :
    Nonempty (TerminalPrism (quasi C)
      ((quasiUnit C).app (op ⦋0⦌) (nerveEquiv.symm t))) :=
  extend_contraction (C := C) (terminalNerve h)

end
end WeakUnits.Geometry.Localization
