module
public import Geometry.TwoPathModels

@[expose] public section

/-! # The map to compact-open paths is natural for fixed-endpoint restriction -/
namespace WeakUnits.Geometry.RelativePaths
open CategoryTheory Opposite
open scoped Simplicial unitInterval
open Pasting Holonomy
open Pasting.Arc (atEnd)
noncomputable section
variable {X Y : Pasting.Simp} {p : Pasting.Map X Y}
    {e : Fin 2 → X.obj 0} {u : Y.obj 1}
open Arc (border across)
open Fillers.FixedMaps (maps push overAt ground restore)
open Theta.Indexed (Extensions)
open Fillers (between basepoint finish)
variable {n m : ℕ}
open PathRealization

open SSet Convexity Prism in
theorem track_square {V W : Pasting.Simp} {a b : Pasting.Map X Y} {c d : Pasting.Map V W}
    (H : Pasting.Homotopy a b) (K : Pasting.Homotopy c d)
    (p : Pasting.Map X V) (q : Pasting.Map Y W)
    (e : ∀ ⦃n⦄ (z : X.obj n) (l : Arrow n 1), q.app (H.run z l) = K.run (p.app z) l)
    (z : space X) (t : I) :
    realize q (Tracks.tracks H z t) = Tracks.tracks K (realize p z) t := by
  obtain ⟨n,s,w,rfl⟩ := simplex_surjective z
  obtain ⟨⟨i,v⟩,u⟩ := covers n (w,StdSimplex.homeomorphI.symm t)
  change (StdSimplex.map (base i) v,StdSimplex.map (tick i) v) =
    (w,StdSimplex.homeomorphI.symm t) at u
  obtain ⟨r,b⟩ := Prod.mk.inj u
  rw [atSimplex_map,Tracks.at_grid H s w t _ _ _ r b,Tracks.at_grid K _ w t _ _ _ r b,
    atSimplex_map,e,p.natural]

def asPath (e : Fin 2 → X.obj 0) :
    C(fixed (X := X) e,Path (vertex X (e 0)) (vertex X (e 1))) :=
  (PathRealization.evaluate _ _).comp (basedHomeo e).toContinuousMap

def onBased (p : Pasting.Map X Y) (e : Fin 2 → X.obj 0) :
    Pasting.Map (between (e 0) (e 1)) (between (p.app (e 0)) (p.app (e 1))) :=
  ((fromBased e).thenMap (push (Theta.Indexed.endpoints p e))).thenMap
    (toBased (fun i => p.app (e i)))

theorem natural_path (p : Pasting.Map X Y) (e : Fin 2 → X.obj 0)
    (z : fixed (X := X) e) (t : I) :
    realize p (asPath e z t) =
      asPath (fun j => p.app (e j)) (restrict p e z) t := by
  have l := track_square (motion (e 0) (e 1)) (motion (p.app (e 0)) (p.app (e 1)))
    (onBased p e) p (fun {_} _ _ => rfl) (realize (toBased e) z) t
  rw [← show realize ((toBased e).thenMap (onBased p e)) z =
    realize (onBased p e) (realize (toBased e) z) from
      ConcreteCategory.congr_hom (realize_comp _ _) z] at l
  let a := push (Theta.Indexed.endpoints p e)
  let b := toBased (fun i => p.app (e i))
  have v : (toBased e).thenMap (onBased p e) = a.thenMap b := rfl
  rw [v,show realize (a.thenMap b) z = realize b (realize a z) from
    ConcreteCategory.congr_hom (realize_comp _ _) z] at l
  exact l

end
end WeakUnits.Geometry.RelativePaths
