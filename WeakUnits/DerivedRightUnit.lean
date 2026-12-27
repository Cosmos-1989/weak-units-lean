module
public import WeakUnits.StrictDerived
public import WeakUnits.WeakRightExtension
public import WeakUnits.PureSite

@[expose] public section

/-! # The derived unit computed by an ordinary right extension after replacement -/
namespace WeakUnits.Theta.Positive.Ran
open Pasting (KanObject HEquiv)
variable {C D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}
variable {P Q : Space W} {Y Z : Space V}

/-- The mate of the chosen injective replacement of the restricted
diagram. The source is unchanged. -/
def derivedUnit (F : Index V W) (P : Space W) :
    Mor P (Strict.obj F (replace (P.pull F))) :=
  Strict.lift (eta (P.pull F))

theorem derivedUnit_counit (F : Index V W) (P : Space W) :
    ((derivedUnit F P).pull F).seq (Strict.counit F (replace (P.pull F))) = eta (P.pull F) :=
  Strict.right _

theorem compare_lift (b : Mor (P.pull F) Y) :
    (Strict.lift b).seq (Strict.compare F Y) = (unit F P).seq (map F b) := by
  have e := unit_natural F (Strict.lift b)
  calc
    _ = ((Strict.lift b).seq (unit F (Strict.obj F Y))).seq (map F (Strict.counit F Y)) := rfl
    _ = ((unit F P).seq (map F ((Strict.lift b).pull F))).seq (map F (Strict.counit F Y)) :=
      congrArg (fun w => Mor.seq w _) e.symm
    _ = (unit F P).seq (map F (Strict.restrictTo (Strict.lift b))) := rfl
    _ = _ := by rw [Strict.right]

theorem derivedUnit_iff (k : ∀ x, KanObject ((P.pull F).obj x)) :
    (derivedUnit F P).Weak ↔ (unit F P).Weak := by
  have h : Fibrant (replace (P.pull F)) := replaced k
  have r : (map F (eta (P.pull F))).Weak :=
    map_weak _ k (Probes.object_kan h) (unit_id _)
  have s : (Strict.compare F (replace (P.pull F))).Weak := Strict.weak h
  have eq := compare_lift (P := P) (F := F) (eta (P.pull F))
  change (derivedUnit F P).seq _ = _ at eq
  constructor
  · intro d x
    apply HEquiv.cancel_right (r x)
    change HEquiv (((unit F P).seq (map F _)).val x)
    rw [← eq]
    exact (d x).comp (s x)
  intro d x
  apply HEquiv.cancel_right (s x)
  change HEquiv (((derivedUnit F P).seq _).val x)
  rw [eq]
  exact (d x).comp (r x)

theorem derived_fibrant (k : ∀ x, KanObject ((P.pull F).obj x)) :
    Fibrant (Strict.obj F (replace (P.pull F))) :=
  Strict.fibrant F (replaced k)

end WeakUnits.Theta.Positive.Ran
