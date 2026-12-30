module
public import Geometry.PathComponentReflection

@[expose] public section

/-! # The map to ordinary paths distinguishes all components of the realized Kan path space -/
namespace WeakUnits.Geometry.PathRealization
open CategoryTheory Opposite SSet Convexity
open scoped Simplicial unitInterval
open Pasting
open Pasting.Arc (atEnd fibre)
open Pasting.Fillers (head finish basepoint between finish_kan)
noncomputable section
variable {X : Pasting.Simp} {x y : X.obj 0}
open Holonomy
open ComponentsOfSpace (joined_iff)

theorem labelled_iff (k : KanObject X) {v w : (between x y).obj 0} :
    (evaluate x y (vertex _ v)).Homotopic (evaluate x y (vertex _ w)) ↔
      (between x y).cls v = (between x y).cls w :=
  ⟨reflects k,fun h => of_joined ((joined_iff.mpr h).map (evaluate x y).continuous)⟩

theorem on_points (k : KanObject X) (a b : space (between x y)) :
    (evaluate x y a).Homotopic (evaluate x y b) ↔ Joined a b := by
  refine ⟨fun h => ?_,fun e => of_joined (e.map (evaluate x y).continuous)⟩
  obtain ⟨_,s,w,rfl⟩ := simplex_surjective a
  obtain ⟨_,t,z,rfl⟩ := simplex_surjective b
  have l := corner_joined s 0 w
  have r := corner_joined t 0 z
  have i := of_joined (l.map (evaluate x y).continuous)
  have j := of_joined (r.map (evaluate x y).continuous)
  exact l.symm.trans ((joined_iff.mpr (reflects k (i.trans (h.trans j.symm)))).trans r)

def pathClass (x y : X.obj 0) : ZerothHomotopy (space (between x y)) →
    Path.Homotopic.Quotient (vertex X x) (vertex X y) :=
  ZerothHomotopy.lift (fun a => Path.Homotopic.Quotient.mk (evaluate x y a))
    (fun _ _ q => Path.Homotopic.Quotient.eq.mpr
      (of_joined (Joined.map ⟨q⟩ (evaluate x y).continuous)))

theorem injective (k : KanObject X) : Function.Injective (pathClass x y) := by
  intro a b h
  obtain ⟨a,rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨b,rfl⟩ := ZerothHomotopy.mk_surjective b
  have t := (on_points k a b).mp (Path.Homotopic.Quotient.eq.mp h)
  exact ZerothHomotopy.sound t.somePath

end
end WeakUnits.Geometry.PathRealization
