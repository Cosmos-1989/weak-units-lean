module
public import WeakUnits.InertCore

@[expose] public section

/-! # Reading the pure core on the same set of inert globes -/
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

abbrev atShape (g : (disc S pt).cat.Obj) : Shape U :=
  ⟨g.val,all _ g.property⟩

abbrev project (g : (disc S pt).cat.Obj) {f : C.hom g.val z.val} (h : S.inert f) :
    (allowed U).hom (coord U (atShape pt all g)) (coord U z) :=
  leg U f (r.embed _ h)

def readPure (Y : Pre (allowed U)) :
    Map (mapping ((system r).core (coord U z)) Y)
      ((probes pt z.val).maps (inner r pt all Y)) where
  app a :=
    { val := fun g => ⟨fun t =>
        (a.val (x := coord U (atShape pt all g)) (project r pt all z g t.1.property) ((system r).coreAt (f := project r pt all z _ t.1.property) t.1.property g.property)).val
          t.2 trivial,
        fun u t => (a.val (x := coord U (atShape pt all g)) (project r pt all z g t.1.property)
          ((system r).coreAt (f := project r pt all z _ t.1.property) t.1.property g.property)).natural u t.2 trivial⟩
      natural := fun {g h _} _ k t => Pasting.val_eq
        (a.natural (x := coord U (atShape pt all g)) (y := coord U (atShape pt all h))
          (project r pt all (atShape pt all h) g k) (project r pt all z h t.1.property)
          ((system r).coreAt (f := project r pt all z _ t.1.property) t.1.property h.property)) t.2 trivial }
  natural _ _ := rfl

def assemblePure (a : ((probes pt z.val).maps (inner r pt all Y)).obj n) :
    Expansion.Core (system r) (coord U z) (power Y (Pasting.full (simplex n))) where
  val := by
    intro g i h u
    cases g with
    | none => cases i
    | some g =>
      exact ⟨fun t _ => (a.val ⟨g.val,h⟩).app (⟨i.val,u⟩,t),
        fun v t _ => (a.val ⟨g.val,h⟩).natural v (⟨i.val,u⟩,t)⟩
  res := by
    intro g l i j h k u v f e
    subst i
    cases g with
    | none => cases (show Empty from (allowed U).mul f j)
    | some g =>
      cases l with
      | none => cases j
      | some l =>
        apply PartialMap.ext
        intro m t _
        exact a.natural (x := ⟨g.val,h⟩) (y := ⟨l.val,k⟩) f.val
          (S.inert_cancel (b := j.val) (a := f.val) v u) (⟨j.val,v⟩,t)

def pureCore (Y : Pre (allowed U)) :
    SimpIso (mapping ((system r).core (coord U z)) Y)
      ((probes pt z.val).maps (inner r pt all Y)) where
  to := readPure r pt all z Y
  inv := ⟨fun a => (assemblePure r pt all z a).label,by
    intro m n w a
    apply by_globes
    intro g f i u
    cases g with
    | none => cases f
    | some g =>
      exact (assemblePure r pt all z (((probes pt z.val).maps (inner r pt all Y)).act w a)).read f u i |>.trans
        (congrArg (fun v => (changeParameter Y w).app (x := some g) v) ((assemblePure r pt all z a).read f u i)).symm⟩
  left := by
    intro m a
    apply by_globes
    intro g f i u
    cases g with
    | none => cases f
    | some g => exact (assemblePure r pt all z ((readPure r pt all z Y).app a)).read f u i
  right a := Mor.ext fun g _ t => Pasting.val_eq
    ((assemblePure r pt all z a).read (project r pt all z g t.1.property)
      g.property t.1.property) t.2 trivial

end Augmented
end
end WeakUnits.Theta.Positive
