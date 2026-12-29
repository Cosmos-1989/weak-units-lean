module
public import WeakUnits.RegularFromFibres
public import WeakUnits.SaturatedFibreTest

@[expose] public section

/-! # The outer identity and two-out-of-six tests are fibrewise over a Kan space -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Simp Map KanObject KanFibration Arrow HEquiv SimpIso)
open Entire (represented)
open Entire.Saturation (rep)
noncomputable section
namespace OverConstant
variable {C : Cat} {W X Y : Pre C} {S K L : Simp} {x y : C.Obj} {n m : Nat}
open Normalize (constant)
namespace Outer
open Prolong (graph read Segal)
open Prolong.Full (rows)
open Pasting (StringDiagram)
variable {T U : Pre (delta C)} (p : Family T S)

open Prolong.Full (identityAt axis side AxisComplete)
open Pasting.Degeneracy (inject)
open Pasting.ComponentsOf (fibre_image inject_fibres)

def source (T : Pre (delta C)) : Map (axis T 1) (axis T 0) :=
  Prolong.vread (rows T) C.pt 0

theorem source_identity (T : Pre (delta C)) :
    (identityAt T).thenMap (source T) = Pasting.identity _ :=
  Map.ext fun t => (T.comp (x := (0,C.pt)) (y := (1,C.pt)) (z := (0,C.pt))
    (Arrow.pick 0,C.unit C.pt) (Arrow.drop 1,C.unit C.pt) t).trans
    ((congrArg (fun u => (T.act (x := (0,C.pt)) (y := (0,C.pt)) u).app t)
      (split_vertex C.pt (0 : Fin 2))).trans (T.ident (x := (0,C.pt)) t))

theorem identity_over :
    (identityAt T).thenMap (p.proj.val (1,C.pt)) = p.proj.val (0,C.pt) :=
  Map.ext (p.proj.natural (x := (1,C.pt)) (y := (0,C.pt)) (Arrow.drop 1,C.unit C.pt))

theorem source_over :
    (source T).thenMap (p.proj.val (0,C.pt)) = p.proj.val (1,C.pt) :=
  Map.ext (at_vertex p (x := C.pt) 0)

theorem test_iff (k : KanObject S) :
    HEquiv (inject (identityAt T)) ↔ ∀ s, HEquiv (inject (identityAt (p.fibre s))) :=
  inject_fibres (identity_over p) (source_over p) (source_identity T)
    (p.kan (1,C.pt)) (p.kan (0,C.pt)) k

theorem identity_iff (s : S.obj 0) (t : (axis (p.fibre s) 1).obj m) :
    (identityAt T).saturation.has (Subtype.val t) ↔ (identityAt (p.fibre s)).saturation.has t :=
  fibre_image (identity_over p) (source_over p) (source_identity T) (p.kan (1,C.pt)) t

theorem complete_iff (k : KanObject S) :
    AxisComplete T ↔ ∀ s, AxisComplete (p.fibre s) := by
  constructor
  · intro d s
    refine ⟨(test_iff p k).mp d.test s,?_⟩
    intro t a b
    exact (identity_iff p s _).mp (d.contains (Subtype.val t)
      ((identity_iff p s _).mpr a) ((identity_iff p s _).mpr b))
  intro d
  refine ⟨(test_iff p k).mpr (fun s => (d s).test),?_⟩
  intro t a b
  let s := (p.proj.val (3,C.pt)).app t
  let v : (axis (p.fibre s) 3).obj 0 := ⟨t,(S.constant_zero s).symm⟩
  exact (identity_iff p s ((side (p.fibre s) 1 2 (by decide) (by decide)).app v)).mpr
    ((d s).contains v ((identity_iff p s _).mp a) ((identity_iff p s _).mp b))

end Outer
end OverConstant
end
end WeakUnits.Theta.Positive.Rect.Algebra
