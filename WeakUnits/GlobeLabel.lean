module
public import WeakUnits.CountPositions

@[expose] public section

/-! # A classifying globe for every parallel arrow -/
namespace WeakUnits.Interval
open Theta Collapse
variable {C : Type} {A B : Category C}

def Chain.unitSpoke (A : Category C) (a : C) : Spokes A 1 where
  obj i _ := if i = 0 then A.src a else A.dst a
  arr _ := a
  src i := (ite_eq_left (show i.val = 0 by omega)).symm
  dst i := (ite_eq_right (Nat.succ_ne_zero _)).symm

noncomputable def Chain.single (A : Category C) (a : C) := (unitSpoke A a).build

theorem Chain.single_total (A : Category C) (a : C) :
    (single A a).total = a := (unitSpoke A a).build_edge ⟨0,by decide⟩

noncomputable def Stack.globe (T : Stack A B) (a : C) : Label T (topGlobe 2).obj where
  obj := (Chain.unitSpoke B a).obj
  col _ := Chain.single A a
  src i := (congrArg B.src (Chain.single_total A a)).trans ((Chain.unitSpoke B a).src i)
  dst i := (congrArg B.dst (Chain.single_total A a)).trans ((Chain.unitSpoke B a).dst i)

theorem Stack.globe_total (T : Stack A B) (a : C) : (T.globe a).base.total = a :=
  ((T.globe a).base_edge ⟨0,by exact Nat.lt_succ_self _⟩).trans (Chain.single_total A a)

end WeakUnits.Interval

namespace WeakUnits.Rewriting
open Theta Collapse Interval Stack Strict3
variable {P : Rules} {Z : Three P} {E : Type}

noncomputable def Strict3.globe (M : Strict3 E) (a : M.high.hom) : M.Sheet (topGlobe 3).obj where
  obj _ _ := ()
  col _ := (M.grouped .vertical).globe a
  src _ := rfl
  dst _ := rfl

theorem Strict3.globe_total (M : Strict3 E) (a : M.high.hom) :
    (M.globe a).principal = a :=
  ((M.globe a).down.base_edge ⟨0,by exact Nat.lt_succ_self _⟩).trans
    ((M.grouped .vertical).globe_total a)

namespace Computad
variable {C : Computad Z} {i j : C.graph.Obj}

noncomputable def classify₂ (a : C.Two i j) : C.Globe₂ :=
  (lift₂ a _ ((free P).stack.globe_total a.val)).choose

noncomputable def classify₃ (a : C.Top i j) : C.Globe₃ :=
  (lift₃ a _ ((strict Z).globe_total a.val)).choose

theorem classify₂_spec (a : C.Two i j) :
    (classify₂ a).principal.val = a.val ∧ (classify₂ a).src = i ∧ (classify₂ a).dst = j := by
  have h := (lift₂ a _ ((free P).stack.globe_total a.val)).choose_spec
  refine ⟨?_,h.2⟩
  exact (congrArg (fun p => (Label.base p).total) h.1).trans ((free P).stack.globe_total a.val)

theorem classify₃_spec (a : C.Top i j) :
    (classify₃ a).principal.val = a.val ∧ (classify₃ a).src = i ∧ (classify₃ a).dst = j := by
  have h := (lift₃ a _ ((strict Z).globe_total a.val)).choose_spec
  exact ⟨(congrArg Sheet.principal h.1).trans ((strict Z).globe_total a.val),h.2⟩

end Computad
end WeakUnits.Rewriting
