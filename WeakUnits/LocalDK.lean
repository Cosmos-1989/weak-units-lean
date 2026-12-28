module
public import WeakUnits.NativeCriterion

@[expose] public section

variable {width : Nat}

/-! # The DK criterion for maps given on a single hom category -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
noncomputable section

open Theta.Positive Family
namespace Native.Labels
open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
open Outer.DK (sends onHomAt)
open Pasting (HEquiv)

variable {B C : Type} {n d : Nat} {S : Signature B d width} {T : Signature C d width}
    {a : B} {b : C} {A : Layer S} {A' : Layer T} {N : System A.next (site n)}
    {N' : System A'.next (site n)} {h : d < width}
    {D : FamilyOf (n := n+1) (extend h N)}
    {E : FamilyOf (n := n+1) (extend h N')}

theorem realization_square {P Q : Space (site n)} {M : Marking (globes n) P}
    {L : Marking (globes n) Q} {X Y : Pre (theta n)} (g : Marking.Hom M L)
    (f : Transform X Y) {s : Transform (realize M) X} {t : Transform (realize L) Y}
    (y : CompleteSegal Y) (l : Pointwise s) (r : Pointwise t)
    (sq : (insert M).seq (arrow (site n) (s.thenMap f)) =
      (insert M).seq (arrow (site n) ((send g).thenMap t))) :
    Pointwise f ↔ Pointwise (send g) := by
  obtain ⟨v,i,j,_⟩ := Realization.unique M y sq
  have q := Realization.at_shape (a := s.thenMap f) (b := (send g).thenMap t)
    (Quotient.sound (Components.Path.step ⟨v,i,j⟩))
  exact ⟨fun e z => HEquiv.cancel_right (r z) (HEquiv.transport (q z) ((l z).comp (e z))),
    fun w z => HEquiv.cancel_left (l z) (HEquiv.transport (q z).symm ((w z).comp (r z)))⟩

/-- A map of an individual marked nerve, with names for its object and hom actions.
No extension to other walls of either strict globular object is required. -/
structure LocalMap (D : FamilyOf (n := n+1) (extend h N)) (a : B)
    (E : FamilyOf (n := n+1) (extend h N')) (b : C) where
  map : Marking.Hom (D a) (E b)
  obj : A.X a → A'.X b
  hom : ∀ x y : A.X a, Marking.Hom (down D (bd x y)) (down E (bd (obj x) (obj y)))
  onObj : ∀ x, (map.map.val (theta (n+1)).pt).app (m := 0) (String.point N x) =
    String.point N' (obj x)
  onHom : ∀ x y t (v : Cells.Hom (N.atShape t) x y),
    (map.map.val (susp t)).app (m := 0) (String.bead (N := N) (x := t) v) =
      String.bead (N := N') (x := t) (((hom x y).map.val t).app (m := 0) v)

namespace LocalMap
variable (u : LocalMap D a E b)

theorem point (x : A.X a) :
    sends (C := theta n) (send u.map) (atObj D x) = atObj E (u.obj x) :=
  (congrArg (fun q : Mor ((extend h N).space a) (restrict (site (n+1)) (realize (E b))) =>
    (Mor.val q (theta (n+1)).pt).app (m := 0) (String.point N x))
    (Realization.natural u.map)).trans (congrArg (((insert (E b)).val _).app (m := 0)) (u.onObj x))

def induced (x y : A.X a) :=
  onHomAt (send u.map) (u.point x) (u.point y)

theorem labels (x y : A.X a) :
    (inner (bd x y) (insert (D a))).seq (arrow (site n) (u.induced x y)) =
      (u.hom x y).map.seq (inner (bd (u.obj x) (u.obj y)) (insert (E b))) := by
  apply Mor.ext
  intro t m v
  have z := congrArg (fun q : Mor ((extend h N).space a)
      (restrict (site (n+1)) (realize (E b))) =>
    (Mor.val q (susp t)).app (m := m) (String.bead (N := N) (x := t) (b := bd x y) v))
      (Realization.natural u.map)
  have w := ((u.map.map.val (susp t)).natural (Pasting.Arrow.drop m)
    (String.bead (N := N) (x := t) (b := bd x y) v)).trans (u.onHom x y t v)
  have q := ((u.hom x y).map.val t).natural (Pasting.Arrow.drop m) v
  exact Subtype.ext (z.trans (congrArg (((insert (E b)).val (susp t)).app (m := m))
    (w.trans (congrArg (String.bead (N := N') (x := t) (b := bd (u.obj x) (u.obj y))) q.symm))))


theorem hom_test (c : Correct D) (c' : Correct E) (x y : A.X a) :
    Pointwise (u.induced x y) ↔ Pointwise (send (u.hom x y)) := by
  let b' := bd (u.obj x) (u.obj y)
  refine realization_square (u.hom x y) (u.induced x y)
    (complete b' (insert (E b)) (Realization.complete _))
    (c (bd x y)) (c' b') ?_
  refine (congrArg (fun s => Mor.seq s (arrow (site n) (u.induced x y)))
    (inclusion_agrees D (bd x y))).trans ((u.labels x y).trans ?_)
  exact ((congrArg (fun s => Mor.seq s (arrow (site n) (inclusion E b')))
    (Realization.natural (u.hom x y))).trans
    (congrArg (fun s => (u.hom x y).map.seq s) (inclusion_agrees E b'))).symm

theorem criterion (c : Correct D) (c' : Correct E) :
    Pointwise (send u.map) ↔
      (∀ y, ∃ x, Related E b (u.obj x) y) ∧
        ∀ x y, Pointwise (send (u.hom x y)) := by
  have w := Outer.DK.dense_square (send u.map)
    (α := fun x : A.X a => atObj D x) (β := fun y : A'.X b => atObj E y)
    (u := u.obj) u.point (Realization.complete _) (Realization.complete _)
    (dense (D a)) (dense (E b))
  exact w.trans (and_congr Iff.rfl (forall_congr' fun x => forall_congr' (u.hom_test c c' x)))

end LocalMap

end Native.Labels
end
end WeakUnits.Cells
