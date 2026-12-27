module
public import Geometry.QuasicategoryComparisons
public import Geometry.HorizontalInversion
public import Geometry.WordLocalization

@[expose] public section

/-! # The marked nerve map into the underlying quasicategory and its factor on words -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
variable {F : RelFun C D} {G : RelFun D C}

open SegalFibre (Detected detect)
open Tamsamani
open Bisimplicial.Ho (action arrow obj arrows)

open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open SimplicialHo (Inverses Categorical)
open Underlying (byMap parameter)

open SSet.HomotopyCategory (mk homMk)

def quasiUnit (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    CategoryTheory.nerve (Base C) ⟶ quasi C :=
  Functor.whiskerRight (localize C) ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))

theorem quasiUnit_natural (F : RelFun C D) :
    quasiUnit C ≫ inducedQuasi F =
      CategoryTheory.nerveMap (localizer F).functor ≫ quasiUnit D :=
  congrArg (fun v => Functor.whiskerRight v
    ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) (natural F)

theorem invert_marks {x y : (CategoryTheory.nerve (Base C)) _⦋0⦌}
    (e : (CategoryTheory.nerve (Base C)).Edge x y)
    (h : MG.marks C (string e.edge)) :
    IsIso (homMk (e.map (quasiUnit C))) :=
  Underlying.weak_iso (CSS.isComplete C) _ ((MG.presents (identities C)).arrows (string e.edge) h)

def intoHo (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    Base C ⥤ (quasi C).HomotopyCategory where
  obj x := mk ((quasiUnit C).app _ (CategoryTheory.nerveEquiv.symm x))
  map f := homMk ((CategoryTheory.nerve.edgeMk f).map (quasiUnit C))
  map_id x := by
    rw [CategoryTheory.nerve.edgeMk_id]
    exact SSet.HomotopyCategory.homMk_id _
  map_comp f g := by
    obtain ⟨t⟩ := (CategoryTheory.nerve.nonempty_compStruct_iff f g (f ≫ g)).mpr rfl
    exact (SSet.HomotopyCategory.homMk_comp_homMk (t.map (quasiUnit C))).symm

theorem intoHo_inverts (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    (weak C).IsInvertedBy (intoHo C) := by
  intro x y f h
  exact invert_marks (CategoryTheory.nerve.edgeMk f) h

def fromWords (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    Words C ⥤ (quasi C).HomotopyCategory :=
  Categories.lift (intoHo C) (intoHo_inverts C)

theorem unit_word (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    includeWords C ⋙ fromWords C = intoHo C :=
  Categories.factor _ _

end
end WeakUnits.Geometry.Localization
