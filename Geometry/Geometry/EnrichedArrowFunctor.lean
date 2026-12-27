module
public import Geometry.QuasiUnit
public import Geometry.HorizontalCategory
public import Geometry.DetectEquivalences
public import WeakUnits.EnrichedFixedArrows

@[expose] public section

/-! # An enriched string map respects paths between presheaf transformations -/

namespace WeakUnits.Geometry.Localization.Enrichment
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan
open Rezk.Kan.Enriched (strings liftOrdinary atDegree)
open Theta.Positive (Theory Related)
open Theta.Positive.Rect.Multi (diagrams)
open SSet.HomotopyCategory (mk homMk)
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {Z : Tamsamani.Space.{1} 1}
    {X Y : (diagrams M).Obj}

def onNerve (u : Tamsamani.Hom (Enriched.strings M) Z) :
    CategoryTheory.nerve (Base (diagrams M)) ⟶ Ho.horizontal Z where
  app p := ↾fun x => u.app (p := MG.key p.unop.len) (k := 0)
    ((liftOrdinary M).app (p := MG.key p.unop.len) (k := 0) (string x))
  naturality := by
    intro p q b
    apply ConcreteCategory.hom_ext
    intro x
    exact ((liftOrdinary M).comp u).nat (p := MG.key q.unop.len) (q := MG.key p.unop.len)
      (Large.delta b.unop,()) (Tamsamani.Delta.ident 0) (string x)

def induced (u : Tamsamani.Hom (Enriched.strings M) Z) : Base (diagrams M) ⥤ Ho.raw Z where
  obj x := mk ((onNerve u).app _ (CategoryTheory.nerveEquiv.symm x))
  map f := homMk ((CategoryTheory.nerve.edgeMk f).map (onNerve u))
  map_id x := by
    rw [CategoryTheory.nerve.edgeMk_id]
    erw [SSet.Edge.map_id]
    exact SSet.HomotopyCategory.homMk_id _
  map_comp f g := by
    obtain ⟨t⟩ := (CategoryTheory.nerve.nonempty_compStruct_iff f g (f ≫ g)).mpr rfl
    exact (SSet.HomotopyCategory.homMk_comp_homMk (t.map (onNerve u))).symm

def fixed (u : Tamsamani.Hom (Enriched.strings M) Z) (X Y : (diagrams M).Obj) :=
  (Enriched.arrow X Y).comp (MG.onArrows u (Enriched.vertex X) (Enriched.vertex Y))

theorem edge (u : Tamsamani.Hom (Enriched.strings M) Z) (f : (diagrams M).Hom X Y) :
    (induced u).map (X := ⟨X⟩) (Y := ⟨Y⟩) f =
      homMk (Ho.asEdge (x := u.app (Enriched.vertex X)) (y := u.app (Enriched.vertex Y))
        ((fixed u X Y).app (p := ()) (k := 0) f.plain)) := by
  apply congrArg homMk
  apply SSet.Edge.ext
  let z := (CategoryTheory.nerve.edgeMk (C := Base (diagrams M)) (x := ⟨X⟩) (y := ⟨Y⟩) f).edge
  let q := (liftOrdinary M).app (p := MG.edge) (k := 0) (string z)
  exact congrArg (u.app (p := MG.edge) (k := 0)) (MG.recover (A := atDegree M 0) q).symm

theorem respects (u : Tamsamani.Hom (Enriched.strings M) Z) (h : Fibrant Z)
    {f g : (diagrams M).Hom X Y} (e : Related f g) :
    (induced u).map (X := ⟨X⟩) (Y := ⟨Y⟩) f = (induced u).map (X := ⟨X⟩) (Y := ⟨Y⟩) g := by
  rw [edge,edge]
  exact congrArg (Ho.descend h _ _)
    (congrArg (Tamsamani.pcMap (n := 0) (fixed u X Y) ()) e)

end
end WeakUnits.Geometry.Localization.Enrichment
