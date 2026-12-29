module
public import WeakUnits.GluedFibrations

@[expose] public section

/-! # Restriction of a family along a path and lifting at either endpoint -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}
variable {D : Sub B} {u : Map D.toSimp C} {p : Map X C} {q : Map Y B}
open PathObject MappingPath
open Fillers (inc)
variable {U R : Sub T}
namespace Motion
variable (H : Map D.toSimp (path C)) (i j : Fin 2)

abbrev atTime := H.thenMap (ev C i)
abbrev onPath (p : Map X C) := Fork.obj H (paths p)
abbrev fibre (p : Map X C) := Fork.obj (atTime H i) p

def evaluate (p : Map X C) : Map (onPath H p) (fibre H i p) where
  app z := ⟨z.fst,(ev X i).app z.snd,congrArg (ev C i).app z.meet⟩
  natural f z := Fork.Pair.ext rfl ((ev X i).natural f z.snd)

def atCorner (p : Map X C) : Map (fibre H i p) (Fork.obj p (ev C i)) where
  app z := ⟨z.snd,H.app z.fst,z.meet.symm⟩
  natural f z := Fork.Pair.ext rfl (H.natural f z.fst)

theorem eval_trivial (k : Fills p) : TrivialFibration (evaluate H i p) := by
  intro T U R d a b e
  obtain ⟨s,r,l⟩ := endpoint k i d (a.post (Fork.last H (paths p))) (b.post (atCorner H i p))
    (PartialMap.ext fun x h => Fork.Pair.ext (congrArg Fork.Pair.snd (val_eq e x h))
      ((a.val x h).meet.symm.trans (congrArg H.app (congrArg Fork.Pair.fst (val_eq e x h)))))
  have w : (b.post (Fork.first _ _)).post H = s.post (paths p) :=
    PartialMap.ext fun x h => (congrArg Fork.Pair.snd (val_eq l x h)).symm
  exact ⟨Fork.make (b.post (Fork.first _ _)) s w,
    PartialMap.ext fun x h => Fork.Pair.ext (congrArg Fork.Pair.fst (val_eq e x h)).symm
      (val_eq r x h),
    PartialMap.ext fun x h => Fork.Pair.ext rfl (congrArg Fork.Pair.fst (val_eq l x h))⟩

end Motion
end
end WeakUnits.Pasting.Horn.Classifier
