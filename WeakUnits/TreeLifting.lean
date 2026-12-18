module
public import WeakUnits.TreeEvaluation

@[expose] public section

/-! # The free inclusion has the left lifting property against every right map -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace SmallObject
noncomputable section
open Classical

variable {I : Type} {J : I → Test C} {i : I}

open Raw
namespace Square
variable {p : Transform Y Z}

variable (s : Square J X p)
  {a : Input J X i}

variable (l : ∀ i, Lifts (J i).inc p)

theorem old_ready (t : (X.obj x).obj n) : s.Ready (.old t) ((s.top.val x).app t) :=
  ⟨rfl,fun _ => apply_eq s.comm t,fun u => congrArg some ((s.top.val x).natural u t),
    fun f => congrArg some (s.top.natural f t)⟩

theorem complete_cell (h : Admissible a) (q : ∃ w, s.Fits a (s.results a) w)
    (t : ((J i).dst.obj x).obj n) : s.Ready (plug a t) (((Classical.choose q).val x).app t) := by
  refine ⟨s.on_cell q t,fun _ => apply_eq ((Classical.choose_spec q).2 h) t,?_,?_⟩
  · intro m u
    rw [vplug h.toCompatible]
    exact (s.on_cell q _).trans (congrArg some (((Classical.choose q).val x).natural u t))
  intro y f
  rw [hplug h.toCompatible]
  exact (s.on_cell q _).trans (congrArg some ((Classical.choose q).natural f t))

include l in
theorem total {t : Raw J X x n} (h : Good t) : ∃ v, s.Ready t v := by
  induction h with
  | old u => exact ⟨_,s.old_ready u⟩
  | @add x n i a g k t z ih =>
    have b : Admissible a := ⟨k,g⟩
    rw [← outside a t z]
    exact ⟨_,s.complete_cell b (filler ih b (l i)) t⟩

def evalAt (t : ((free J X).obj x).obj n) := Classical.choose (s.total l t.property)

theorem reads (t : ((free J X).obj x).obj n) : s.Ready t.val (s.evalAt l t) :=
  Classical.choose_spec (s.total l t.property)

def diagonal : Transform (free J X) Y where
  val _ :=
    { app := s.evalAt l
      natural := fun u t => Option.some.inj ((s.reads l _).1.symm.trans ((s.reads l t).2.2.1 u)) }
  natural f t := Option.some.inj ((s.reads l _).1.symm.trans ((s.reads l t).2.2.2 f))

theorem left : (unit J X).thenMap (s.diagonal l) = s.top :=
  Transform.ext fun _ _ t => Option.some.inj
    ((s.reads l (((unit J X).val _).app t)).1.symm.trans (s.old_ready t).1)

theorem right : (s.diagonal l).thenMap p = s.bottom :=
  Transform.ext fun _ _ t => (s.reads l t).2.1 t.property

end Square

theorem free_lifts (J : I → Test C) (X : Pre C) {p : Transform Y Z}
    (l : ∀ i, Lifts (J i).inc p) : Lifts (unit J X) p := by
  intro f g e
  let s : Square J X p := ⟨f,g,e⟩
  exact ⟨s.diagonal l,s.left l,s.right l⟩

end
end SmallObject
end WeakUnits.Theta
