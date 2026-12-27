module
public import WeakUnits.PairedLifting
public import WeakUnits.ColumnIntersections

@[expose] public section

/-! # The endpoint fibration on positive suspension diagrams -/
namespace WeakUnits.Theta.Positive.GlobeTest
open Site Strings Collapse.Wreath
open Pasting (Simp Map Arrow PartialMap Sub KanFibration KanObject HEquiv)
open Pasting.Families (pi)
noncomputable section
variable {C : Cat} {W : Wide C} {P Q : Space W}
    {x y z : C.Obj} {n m : Nat} {K : Simp} {U V : Sub K}

variable {E F : Space W.step} {R : Shape C}

def ends (x : C.Obj) (j : Bool) : Hom (pt C) (susp x) :=
  if j then target x else source x

theorem mem (W : Wide C) (x : C.Obj) (j : Bool) : W.step.has (ends x j) := by
  cases j <;> exact vertex_mem _ _ _

abbrev endpoints (E : Space W.step) (x : C.Obj) :=
  Probes.restrictAll (C := wreath C) (x := susp x) (D := fun _ : Bool => pt C) E (ends x) (mem W x)

theorem agree_ends (x : C.Obj) (v : Bool → (E.obj (pt C)).obj n) : Agrees E (ends x) v := by
  intro S i j r s l k e
  have q : i = j := by
    have g := congrArg (fun t : Hom S (susp x) => t.outer.first) e
    cases i <;> cases j <;> first | rfl | exact (Nat.zero_ne_one g).elim | exact (Nat.zero_ne_one g.symm).elim
  subst j
  have u : r = s := horizontal_ext (Arrow.ext fun a h =>
    (Nat.eq_zero_of_le_zero (r.outer.bound a h)).trans (Nat.eq_zero_of_le_zero (s.outer.bound a h)).symm)
  subst s
  rfl

theorem endpoints_kan (k : Lifts E) (x : C.Obj) : KanFibration (endpoints E x) := by
  intro K U V i z a b g
  let u := fun j => b.post (Pasting.Families.atCoord (fun _ : Bool => E.obj (pt C)) j)
  obtain ⟨d,t,e⟩ := k (ends x) (mem _ _) i z a u
    (fun _ _ => agree_ends _ _) (fun j => PartialMap.ext fun v w =>
      congrFun (Pasting.val_eq g v w) j)
  exact ⟨d,t,PartialMap.ext fun v w => funext fun j => Pasting.val_eq (e j) v w⟩

theorem endpoints_natural (E : Space W.step) (f : C.hom x y) (h : W.has f)
    (s : (E.obj (susp y)).obj n) :
    (endpoints E x).app ((E.act (up f) (up_mem h)).app s) = (endpoints E y).app s := by
  exact funext fun i => (E.comp (ends x i) (up f) (mem W _ _) (up_mem h) s).trans
    (Probes.action_eq E _ _ (point_one (q := ends y i) (by cases i <;> rfl)) s)

end
end WeakUnits.Theta.Positive.GlobeTest
