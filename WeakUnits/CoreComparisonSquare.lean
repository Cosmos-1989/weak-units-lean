module
public import WeakUnits.PureCoreReading

@[expose] public section

/-! # Naturality of the two core tests for change of site -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented
variable {S : Support C} {U : Subsite W}
  (r : Closed S U) (pt : S.globe C.pt) (all : ∀ x, S.globe x → U.mem x)
  {X : Pre C} {Y : Pre (allowed U)}
open Pasting (simplex PartialMap SimpIso)
variable (z : Shape U)


def represent (x : C.Obj) (T : Pre C) : SimpIso (T.obj x) (mapping (full (yo x)) T) where
  to :=
    { app := fun t =>
        { val := fun f _ => ⟨fun b _ => (T.act f).app ((T.obj x).act b t),
            fun u b _ => (congrArg (T.act f).app ((T.obj x).comp u b t).symm).trans
              ((T.act f).natural u _)⟩
          natural := fun a f _ => PartialMap.ext fun _ _ => (T.comp a f _).symm }
      natural := fun u t => Label.ext fun f _ => PartialMap.ext fun b _ =>
        congrArg (T.act f).app ((T.obj x).comp b u t) }
  inv := ⟨fun t => t.point.val (Arrow.ident _) trivial,
    fun u t => t.point.natural u (Arrow.ident _) trivial⟩
  left t := (T.ident _).trans ((T.obj x).ident t)
  right t := Label.ext fun f _ => PartialMap.ext fun b _ =>
    (congrArg (T.act f).app (t.point.natural b (Arrow.ident _) trivial).symm).trans
      (Pasting.val_eq (t.repr f) b trivial)

def outerMap (x : C.Obj) (T : Pre C) :
    Map (T.obj x) ((probes pt x).maps (outer pt T)) :=
  ((represent x T).to.thenMap (restrictMap T (top (S.core x)))).thenMap
    (ordinaryCore pt x T).to

def innerMap (Y : Pre (allowed U)) :
    Map (Y.obj (coord U z)) ((probes pt z.val).maps (inner r pt all Y)) :=
  ((represent (coord U z) Y).to.thenMap
    (restrictMap Y (top ((system r).core (coord U z))))).thenMap (pureCore r pt all z Y).to

theorem comparison (u : Transform (cut U X) Y) :
    (u.val (coord U z)).thenMap (innerMap r pt all z Y) =
      (outerMap pt z.val X).thenMap ((track r pt all u).out (probes pt z.val)) := by
  apply Pasting.Map.ext
  intro n t
  apply Mor.ext
  intro g m s
  let f := project r pt all z g s.1.property
  exact ((u.natural f ((X.obj z.val).act s.2 t)).trans
    (congrArg (Y.act f).app ((u.val (coord U z)).natural s.2 t))).symm


end Augmented
end
end WeakUnits.Theta.Positive
