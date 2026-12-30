module
public import WeakUnits.UpperExtensionSpace
public import WeakUnits.IndexedGenerators

@[expose] public section

/-! # Tests at the vertices of a diagram for lifting through the last dimension -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Positive Positive.PureSite
open PureSite.Term (on_skeleton skeletonOf)
open Pasting (Simp Map)
open Pasting.Arc (atEnd)
open Pasting.Fillers (Acyclic)
noncomputable section
variable {J : Category.{0,0}} {n : Nat} {a b : J.Obj}
    {X : SetPre (siteCat n)} {Y : Pre (siteCat n)}
    {M : Source J (siteCat n)} {T : Target J (siteCat n)}
namespace UpperPaths

def skeleton (M : Source J (siteCat n)) : Parts M where
  part a := skeletonOf (M.obj a)
  stable _ _ h := (on_skeleton _).mpr ((on_skeleton _).mp h)

def Test (e : Fin 2 → (labels X Y).obj 0) (v : (labels (skeletonOf X).asPre Y).obj 1) :=
  Upper.Faces (fun j => (allLabels X Y).app (e j)) ((partLabels (skeletonOf X) Y).app v)

theorem lift (e : Fin 2 → (labels X Y).obj 0) (v : (labels (skeletonOf X).asPre Y).obj 1)
    (h : PureSite.Target 0 Y) (p : X.obj (siteCat n).pt → False)
    (s : ∀ j, (along (skeletonOf X).embed Y).app (e j) = atEnd v j)
    (q : Test e v) : Acyclic (Extensions (along (skeletonOf X).embed Y) e v) := by
  let D := skeletonOf X
  have u (j) : (select Y (top D)).app ((allLabels X Y).app (e j)) =
      atEnd ((partLabels D Y).app v) j := congrArg (partLabels D Y).app (s j)
  intro L W
  exact Acyclic.retract (Upper.acyclic _ _ u h q p)
    (PathRestriction.translate (allLabels X Y) (partLabels D Y) (fun _ => rfl) e v)
    (PathRestriction.translate (q := along D.embed Y) (asMaps X Y) (partMaps D Y) (fun _ => rfl)
      (fun j => (allLabels X Y).app (e j)) ((partLabels D Y).app v)) (fun _ => rfl) W

variable (e : Fin 2 → (maps M T).obj 0) (v : (maps (skeleton M).source T).obj 1)

def Tests : Prop := ∀ a, Test (fun j => (e j).val a) (v.val a)

theorem across (k : Tests e v) (f : J.Hom a b) :
    Test (fun j => (cross M T f).app (e j)) ((cross (skeleton M).source T f).app v) := by
  intro t
  obtain ⟨w,u,l⟩ := k b t
  exact ⟨((T.res f).val _).app w,fun j => (Pasting.Arc.natural ((T.res f).val _) w j).symm.trans
    (congrArg ((T.res f).val _).app (u j)),fun i d =>
      ((T.res f).natural i w).symm.trans (congrArg ((T.res f).val _).app (l i d))⟩

end UpperPaths
end
end WeakUnits.Theta.Indexed
