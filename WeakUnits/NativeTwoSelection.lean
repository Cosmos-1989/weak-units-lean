module
public import WeakUnits.WordIdentity

@[expose] public section

variable {width : Nat}

/-! # Strict weak-unit-preserving selectors for arbitrary two-dimensional inputs -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Ordinary
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Realization (send realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
variable {B : Type} {d : Nat} {S : Signature B d width} {A : Layer S}
    {a : B} {x : A.X a} {L : Layer A.next} {K : Layer L.next}
    {h : d < width} {j : d+1 < width}
noncomputable section

variable {F : FamilyOf (n := 2) (extend h (extend j (Native.constant K (site 0))))}
  {k : ProductCompatible (down (down F))}
  (u : LayerTest (n := 0) (down F) k) (w : Closed h (down F) a)

variable (v : LayerTest (n := 1) F u.products)


def firstCell (v : LayerTest (n := 1) F u.products) (x : A.X a) : Cells.Hom L x x :=
  (v.unit x).node 0 (Nat.le_refl _)

theorem first_is_unit (x : A.X a) : IsIdentity F a x (OneMap.node K (firstCell u v x)) :=
  (congrArg (IsIdentity F a x) (String.point_empty (v.unit x))).mpr (v.unit_acts x)

theorem first_weak (x : A.X a) : WeakAt (U := F) (v.closed a) (OneMap.node K (firstCell u v x)) :=
  (v.weak_at _).mpr (first_is_unit u v x)

def firstStep (x : A.X a) :=
  (ids u x (v.closed a)).onWords (reduction u (v.closed a) (first_weak u v x))

def lastStep (x : A.X a) : Step (firstStep u v x).next (indiscrete (Words d width).next) K :=
  (ids u x (v.closed a)).onTwo (reduction u (v.closed a) (first_weak u v x))
    (cancel u (v.closed a) (first_weak u v x))

def twoMap (x : A.X a) := String.extendMap (String.extendMap (topMap (lastStep u v x)) j) h

theorem last_preserves (x : A.X a) :
    Labels.Preserves (n := 1) (String.extendMap (topMap (lastStep u v x)) j)
    (one (Words d width) j) (down F) := by
  refine lift_preserves u.marks (fun _ i => Fin.elim0 i) ?_
  intro b q t
  unfold IsIdentity
  rw [ground_eq]
  exact (ids u x (v.closed a)).on_identity (reduction u (v.closed a) (first_weak u v x))
    (cancel u (v.closed a) (first_weak u v x)) q t

theorem two_preserves (x : A.X a) : Labels.Preserves (n := 2) (twoMap u v x) (J₂ h j) F := by
  refine lift_preserves v.marks (last_preserves u v x) (all_word_marks (F := F) _ ?_)
  intro b
  exact (point_acts (F := F) (R' := Related (down F)) rfl (firstCell u v x)).mp
    (first_is_unit u v x)

def twoSelector (x : A.X a) : Marking.Hom (J₂ h j ()) (F a) :=
  arrowAt (two_preserves u v x) ()

abbrev point₂Obj (j : d+1 < width) :=
  String.point (extend j (Native.constant (indiscrete (Words d width).next) (site 0))) (a := ()) ()

theorem two_selected (x : A.X a) :
    ((twoSelector u v x).map.val (theta 2).pt).app (m := 0) (point₂Obj j) =
      String.point (extend j (Native.constant K (site 0))) x :=
  String.point_map (a := ()) (String.extendMap (topMap (lastStep u v x)) j) ()

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
