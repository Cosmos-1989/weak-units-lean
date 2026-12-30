module
public import WeakUnits.MarkedBivariant
public import WeakUnits.RectangularNaturality

@[expose] public section

/-! # Naturality of the three site comparisons for simultaneous changes in both arguments -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Rect Disks
open Pasting (Map)
noncomputable section
variable {n : Nat} {P Q : Space (site n)} {A : Marking (globes n) P}
    {D : Marking (globes n) Q} {T U : Pre (theta n)} (h : Marking.Hom A D) (f : Transform T U)

def pullMarking : Marking.Hom (marking A) (marking D) :=
  ⟨h.map.pull (incl n),h.keep⟩

def pureAction : Map (marked D T).toSimp (marked A U).toSimp :=
  (pullMarking h).derivedAction (f.pull (incl n).toFun)

def rowAction : Map (rectDerived D T).toSimp (rectDerived A U).toSimp :=
  (moved h).derivedAction (f.pull (rho n).toFun)

theorem strict_coherent :
    (h.strictAction f).thenMap (includeStrict A U) =
      (includeStrict D T).thenMap (h.derivedAction f) := by
  apply Pasting.Map.ext
  intro m v
  apply Subtype.ext
  exact congrArg (fun t => Pasting.Map.app t (m := m) ((h.pre T).app v).val)
    (Ran.coherent_target (Ran.identical (site n)) P (arrow _ f))

theorem coherent_pure :
    (h.derivedAction f).thenMap (down A U) = (down D T).thenMap (pureAction h f) := by
  apply Pasting.Map.ext
  intro m v
  apply Subtype.ext
  have l := Ran.res_target (incl n) P (arrow (site n) f)
  have k := Ran.res_source (incl n) h.map (restrict (site n) T)
  exact (congrArg (fun t => Pasting.Map.app t (m := m) ((h.before T).app v).val) l).trans
    (congrArg (fun t => ((Ran.into (P.pull (incl n)) ((arrow (site n) f).pull (incl n))).induce).app
      (Pasting.Map.app t (m := m) v.val)) k)

theorem pure_rows :
    (pureAction h f).thenMap (markedRows A U) = (markedRows D T).thenMap (rowAction h f) := by
  apply Pasting.Map.ext
  intro m v
  apply Subtype.ext
  have l := Ran.res_target (rectangles n) (P.pull (incl n)) ((arrow (site n) f).pull (incl n))
  have k := Ran.res_source (rectangles n) (h.map.pull (incl n)) ((restrict (site n) T).pull (incl n))
  exact (congrArg (fun t => Pasting.Map.app t (m := m)
      (((pullMarking h).before (T.pull (incl n).toFun)).app v).val) l).trans
    (congrArg (fun t => ((Ran.into (P.pull (rho n)) ((arrow (site n) f).pull (rho n))).induce).app
      (Pasting.Map.app t (m := m) v.val)) k)

end
end WeakUnits.Theta.Positive.PureSite
