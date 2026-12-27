module
public import Geometry.EnrichedArrowFunctor

@[expose] public section

/-! # Every map from the simplicial nerve to a complete Segal space inverts weak equivalences -/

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

theorem inverts (P : Theory M) (u : Tamsamani.Hom (Enriched.strings M) Z) (h : Fibrant Z)
    {f : (diagrams M).Hom X Y} (w : (diagrams M).weak f) :
    IsIso ((induced u).map (X := ⟨X⟩) (Y := ⟨Y⟩) f) := by
  obtain ⟨g,_,p,q⟩ := Theta.Positive.Rect.Direct.inverse
    (P.fibrant X.property) (P.fibrant Y.property) (p := f) w
  let b := induced u
  refine ⟨⟨b.map (X := ⟨Y⟩) (Y := ⟨X⟩) g,?_,?_⟩⟩
  · erw [← b.map_comp]
    exact (respects u h (X := X) (Y := X) (f := f.thenMap g) (g := Theta.Transform.id _) p).trans
      (b.map_id ⟨X⟩)
  erw [← b.map_comp]
  exact (respects u h (X := Y) (Y := Y) (f := g.thenMap f) (g := Theta.Transform.id _) q).trans
    (b.map_id ⟨Y⟩)

theorem weak (P : Theory M) (d : CSS.Complete Z) (u : Tamsamani.Hom (Enriched.strings M) Z)
    (x) (w : Enriched.equivalences M x) : MG.Weak Z (u.app x) := by
  let A : (diagrams M).Obj := x.point 0
  let B : (diagrams M).Obj := x.point 1
  let v : (A.val.maps B.val).obj 0 := x.arrow (show (0 : Fin 2) ≤ 1 by decide)
  let f := Theta.Transform.forget v
  have a : (diagrams M).weak (a := A) (b := B) f := w (Pasting.Arrow.pick 0)
  have b := inverts P u d.fibrant (X := A) (Y := B) (f := f) a
  erw [edge u (X := A) (Y := B) f] at b
  have e := (Underlying.weak_iff d _).mpr b
  change MG.Weak Z (u.app (p := MG.edge) (k := 0)
    (MG.segment (A := atDegree M 0) (a := A) (b := B) f.plain)) at e
  dsimp only [f] at e
  erw [Theta.Transform.plain_forget] at e
  exact (congrArg (fun z => MG.Weak Z (u.app (p := MG.edge) (k := 0) z))
    (MG.recover (A := atDegree M 0) x)).mp e

theorem restriction (P : Theory M) (d : CSS.Complete Z) :
    Trivial (restrict (Enriched.includeStrings M) Z) :=
  Enriched.raw d (weak P d)

theorem unmarked (P : Theory M) :
    Invertible (CSS.map (Enriched.includeStrings M)) :=
  (CSS.complete_iff _).mpr fun d => (restriction P d).invertible

end
end WeakUnits.Geometry.Localization.Enrichment
