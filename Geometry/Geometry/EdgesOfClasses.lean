module
public import Geometry.DiscreteRow
public import Geometry.NerveComponents
public import Geometry.QuasiHomotopyCategory

@[expose] public section

/-! # The arrows of the homotopy category are exactly the components of the fixed mapping spaces -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Object endsOf)
open Rezk.Kan
namespace Ho
variable {m n k : ℕ} {X Y Z : Space.{1} 1}
open Large (simplex delta)

open Transfer (dobj)
open SSet (Edge HomotopyCategory)
open SSet.HomotopyCategory (homMk)

abbrev point (x : Object X) : (classes X) _⦋0⦌ := dobj X x

theorem read_point (x : Object X) : One.obj X (point x) = x := by
  change X.res (MG.op (Delta.point (0 : Fin 1))) (Delta.point (0 : Fin 1)) x = x
  have e : Delta.point (0 : Fin 1) = Delta.ident 0 := Delta.ext fun i => by omega
  rw [e]
  exact X.ident x

theorem point_bijective (X : Space.{1} 1) : Function.Bijective (@point X) :=
  Transfer.object_bijective X

theorem ends (x y : Object X) (w : One.Fibre (endsOf x y)) :
    One.vertices (One.put (endsOf x y) w) = endsOf x y := by
  rw [One.vertices_read,One.read_put]

def classEdge (x y : Object X) (w : One.Fibre (endsOf x y)) :
    (classes X).Edge (point x) (point y) :=
  Edge.mk (One.put (endsOf x y) w)
    ((src _).trans ((One.objects X).1 ((congrFun (ends x y w) 0).trans (read_point x).symm)))
    ((tgt _).trans ((One.objects X).1 ((congrFun (ends x y w) 1).trans (read_point y).symm)))

theorem classEdge_bijective (x y : Object X) : Function.Bijective (classEdge x y) := by
  constructor
  · intro a b e
    exact One.put_inj _ (congrArg Edge.edge e)
  intro e
  have h : One.vertices (X := X) e.edge = endsOf x y := by
    funext i
    fin_cases i
    · exact (congrArg (One.obj X) ((src (X := X) _).symm.trans e.src_eq)).trans (read_point x)
    exact (congrArg (One.obj X) ((tgt (X := X) _).symm.trans e.tgt_eq)).trans (read_point y)
  obtain ⟨w,hw⟩ := One.over_tuple _ _ h
  exact ⟨w,Edge.ext hw⟩

abbrev category (X : Space.{1} 1) := (classes X).HomotopyCategory
abbrev obj (x : Object X) : category X := SSet.HomotopyCategory.mk (X := classes X) (point x)
abbrev arrows (x y : Object X) := SegalFibre.strings X (endsOf x y)

def arrow (x y : Object X) (p : SSet.π₀ (arrows x y)) : obj x ⟶ obj y :=
  homMk (classEdge x y ((Large.componentEquiv (MG.fixedHom X x y)).symm p))

theorem arrow_bijective (d : CSS.Complete X) (x y : Object X) :
    Function.Bijective (arrow x y) := by
  let := strict_segal d
  exact (SimplicialHo.edge_bijective (K := classes X) (x := point x) (y := point y)).comp
    ((classEdge_bijective x y).comp (Large.componentEquiv (MG.fixedHom X x y)).symm.bijective)

def homEquiv (d : CSS.Complete X) (x y : Object X) :
    SSet.π₀ (arrows x y) ≃ (obj x ⟶ obj y) :=
  Equiv.ofBijective _ (arrow_bijective d x y)

end Ho
end
end WeakUnits.Geometry.Bisimplicial
