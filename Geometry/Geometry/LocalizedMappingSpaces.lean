module
public import Geometry.SegalHomotopyGroups
public import Geometry.LocalizationResults

@[expose] public section

/-! # Mapping spaces between the given objects of the localization -/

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
open Limits HomotopicalAlgebra SSet.modelCategoryQuillen

def vertex (x : C.Obj) := MG.objectOf (identities C) x

def endpoints (x y : C.Obj) : Tamsamani.Tuple (CSS.presentation C) 1 :=
  MG.endsOf (vertex x) (vertex y)

abbrev HomSpace (x y : C.Obj) := SegalFibre.strings (CSS.presentation C) (endpoints x y)

def forgetEnds (x y : C.Obj) : HomSpace x y ⟶ (localized C).obj (op ⦋1⦌) :=
  (SegalFibre.fixed (CSS.presentation C) (endpoints x y)).ι

def onHom (F : RelFun C D) (x y : C.Obj) :
    HomSpace x y ⟶ HomSpace (F.obj x) (F.obj y) :=
  Large.induced (MG.action F (identities C) (identities D) x y)

theorem onHom_canonical (F : RelFun C D) (x y : C.Obj) :
    onHom F x y ≫ forgetEnds (F.obj x) (F.obj y) =
      forgetEnds x y ≫ (transport F).app (op ⦋1⦌) := rfl

theorem homSpace_fibre (x y : C.Obj) :
    Fibration (SegalFibre.eval (CSS.presentation C) 1) ∧
    IsPullback (forgetEnds x y) (Limits.terminal.from (HomSpace x y))
      (SegalFibre.eval (CSS.presentation C) 1) (SegalFibre.tuple (endpoints x y)) ∧
    SSet.KanComplex (HomSpace x y) :=
  SegalFibre.homotopy_fibre (CSS.isComplete C) (endpoints x y)

structure LocalComparison (F : RelFun C D) : Prop where
  objects : Detected ((transport F).app (op ⦋0⦌))
  mapping : ∀ x y : C.Obj, Detected (onHom F x y)
  strings : ∀ {m} (a : Tamsamani.Tuple (CSS.presentation C) m),
    Detected (SegalFibre.push (CSS.induced F) a)
  levels : ∀ m, Detected ((transport F).app (op ⦋m⦌))

theorem localComparison (d : MG.Equivalence F) : LocalComparison F := by
  have u := MG.mapping_comparison (identities C) (identities D) d
  have p := (MG.standard F (identities C) (identities D)).mpr d
  exact ⟨detect (Rows.inverse p 0), fun x y => detect (u.maps x y),
    fun a => SegalFibre.detect_string u.localized a,fun m => detect (Rows.inverse p m)⟩

theorem Comparison.homs (e : Comparison F G) : LocalComparison F ∧ LocalComparison G :=
  ⟨localComparison e.diagrams.localized.higher.infinity,
   localComparison e.diagrams.localized.higher.swap.infinity⟩

end
end WeakUnits.Geometry.Localization
