module
public import WeakUnits.RectangularDisks

@[expose] public section

/-! # Every marking is detected on the rectangular restriction, in every vertical degree -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

open Strings Collapse.Wreath Positive
namespace Disks

open Rect
variable {P : Space (site n)} {T : Pre (theta n)} (A : Marking (globes n) P)

def atDisk (i : Fin n) (d : Directed (theta n)) (t : (P.obj d.high).obj 0) :=
  ∃ v, A.has i v ∧ HEq t v

def rectMarks : Marking (coordinates n) (P.pull (rho n)) where
  has i := atDisk A i ((disk n i).image (rho n).toFun)

def testOn (p : (P.maps (restrict (site n) T)).obj m) (i : Fin n) (d : Directed (theta n)) :=
  ∀ v, atDisk A i d v → (T.act d.down).saturation.has
    ((p.val d.high).app (m := m) ((P.obj d.high).constant v m,Arrow.ident m))

theorem at_pair (p : (P.maps (restrict (site n) T)).obj m) (i : Fin n) :
    testOn A p i (pair n i).dir ↔ ∀ v, A.has i v →
      (T.act ((globes n).arrow i)).saturation.has
        ((Marking.eval (B := globes n) (P := P) T i v).app p) := by
  constructor
  · exact fun h v g => h v ⟨v,g,HEq.rfl⟩
  rintro h v ⟨w,k,e⟩
  obtain rfl := eq_of_heq e
  exact h _ k

noncomputable def restrictRect (P : Space (site n)) (T : Pre (theta n)) :
    Map (P.maps (restrict (site n) T))
      ((P.pull (rho n)).maps (restrict (axes n) (T.pull (rho n).toFun))) :=
  ⟨fun p => p.pull (rho n),fun _ _ => rfl⟩

theorem detect (p : (P.maps (restrict (site n) T)).obj m) :
    ((rectMarks A).valid (T.pull (rho n).toFun)).has ((restrictRect P T).app p) ↔
      (A.valid T).has p := by
  change (∀ i : Fin n, testOn A p i ((disk n i).image (rho n).toFun)) ↔ _
  exact forall_congr' fun i => (iff_of_eq (congrArg (testOn A p i) (rectangular n i))).trans
    (at_pair A p i)

noncomputable def restrictValid (T : Pre (theta n)) :
    Map (A.valid T).toSimp ((rectMarks A).valid (T.pull (rho n).toFun)).toSimp :=
  ⟨fun p => ⟨_,(detect A p.val).mpr p.property⟩,fun _ _ => rfl⟩

theorem rect_lift (T : Pre (theta n)) (h : Pasting.TrivialFibration (restrictRect P T)) :
    Pasting.TrivialFibration (restrictValid A T) := by
  intro K U V u a b e
  let M := (rectMarks A).valid (T.pull (rho n).toFun)
  obtain ⟨q,f,g⟩ := h u (a.post (A.valid T).incl) (b.post M.incl)
    (congrArg (fun z => Pasting.PartialMap.post z M.incl) e)
  have r {m} (s : K.obj m) (k : V.has s) : (A.valid T).has (q.val s k) :=
    (detect A _).mp (by
      have v : (restrictRect P T).app (q.val s k) = (b.val s k).val := Pasting.val_eq g s k
      rw [v]
      exact (b.val s k).property)
  exact ⟨⟨fun s k => ⟨_,r s k⟩,fun v s k => Subtype.ext (q.natural v s k)⟩,
    Pasting.PartialMap.ext fun s k => Subtype.ext (Pasting.val_eq f s k),
    Pasting.PartialMap.ext fun s k => Subtype.ext (Pasting.val_eq g s k)⟩

end Disks
end WeakUnits.Theta
