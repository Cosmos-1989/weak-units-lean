module
public import Geometry.TransportedSquare
public import Geometry.DiagonalNerveFunctor

@[expose] public section

/-! # Characterization of the image of an arrow by its localized comparison square -/
namespace WeakUnits.Geometry.Localization.VertexTracks
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan
open Ordinary (Relative RelFun)
open Bisimplicial.Ho (horizontal asEdge rawObject)
open Rectangular (hor diag embed vertical)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk homMk_comp_homMk)
variable {C D : Relative.{1,0}} {X Y : Space.{1} 1}
open MG (Ids Object)
open MG.Vertices (Transport)
open Rezk (WeakLaws)
open Bisimplicial.Ho (actual reps)

variable {F : RelFun C D} {h : Ids C} {k : Ids D} {l : WeakLaws D}
  {s : C.Obj → D.Obj} {w : ∀ a, D.Hom (F.obj a) (s a)} {e : ∀ a, D.weak (w a)}
  (T : Transport F h k l s w e) {a b : C.Obj} (f : C.Hom a b)

def represents (u : D.Hom (s a) (s b)) :=
  cls (n := 0) (MG.maps k (s a) (s b)) (p := ()) (T.image f) =
    cls (n := 0) (MG.maps k (s a) (s b)) (p := ()) (point k u)

theorem image_iff (u : D.Hom (s a) (s b)) :
    represents T f u ↔
      homMk (edgeOf k (D.mul (w a) u)) = homMk (edgeOf k (D.mul (F.map f) (w b))) := by
  have j := isIso k (w a) (e a)
  rw [← composite, ← composite, natural T f, cancel_epi]
  exact (detects (CSS.isComplete D) (x := MG.objectOf k (s a)) (y := MG.objectOf k (s b))
    (T.image f) (point k u)).symm.trans eq_comm

end
end WeakUnits.Geometry.Localization.VertexTracks
