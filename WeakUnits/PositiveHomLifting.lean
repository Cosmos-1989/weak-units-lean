module
public import WeakUnits.SuspendedOverlaps
public import WeakUnits.EquivalenceOnFibres

@[expose] public section

/-! # Iterating the two-face test in a strict fibre -/
namespace WeakUnits.Theta.Positive.GlobeTest
open Site Strings Collapse.Wreath
open Pasting (Simp Map Arrow PartialMap Sub KanFibration KanObject HEquiv)
open Pasting.Families (pi)
noncomputable section
variable {C : Cat} {W : Wide C} {P Q : Space W}
    {x y z : C.Obj} {n m : Nat} {K : Simp} {U V : Sub K}

variable {E F : Space W.step} {R : Shape C}


variable {a b : Obj E}

def forget (E : Space W.step) (a b : Obj E) (x : C.Obj) :
    Map ((space E a b).obj x) (E.obj (susp x)) := ⟨Subtype.val,fun _ _ => rfl⟩

theorem lifts_hom (k : Lifts E) (a b : Obj E) : Lifts (space E a b) := by
  intro x y f h K U V i z u v g r
  let t := fun j => (v j).post (forget E a b x)
  obtain ⟨d,l,e⟩ := k (fun j => up (f j)) (fun j => up_mem (h j)) i z
    (u.post (forget E a b y)) t
    (fun s w => agree_up f _ (g s w)) (fun j => PartialMap.ext fun s w =>
      congrArg Subtype.val (Pasting.val_eq (r j) s w))
  have fits {m} (s : K.obj m) (w : V.has s) : (slice E a b y).has (d.val s w) := by
    have q := (endpoints_natural E _ (h false) (d.val s w)).symm.trans
      (congrArg (endpoints E x).app (Pasting.val_eq (e false) s w))
    exact ⟨(congrFun q false).trans ((v false).val s w).property.1,
      (congrFun q true).trans ((v false).val s w).property.2⟩
  exact ⟨⟨fun s w => ⟨d.val s w,fits s w⟩,fun j s w => Subtype.ext (d.natural j s w)⟩,
    PartialMap.ext fun s w => Subtype.ext (Pasting.val_eq l s w),
    fun j => PartialMap.ext fun s w => Subtype.ext (Pasting.val_eq (e j) s w)⟩

theorem kan_hom (k : Lifts E) (a b : Obj E) (x : C.Obj) : KanObject ((space E a b).obj x) :=
  KanFibration.domain (Pasting.TrivialFibration.kan (iso E a b x).trivial)
    (Pasting.Over.kan _ (endpoints_kan k x) _)

structure Good (P : Space W) : Prop where
  kan : ∀ x, KanObject (P.obj x)
  tests : Lifts P

theorem good (k : Fibrant P) : Good P := ⟨Probes.object_kan k,lifts P k⟩

theorem Good.hom (k : Good E) (a b : Obj E) : Good (space E a b) :=
  ⟨kan_hom k.tests a b,lifts_hom k.tests a b⟩

end
end WeakUnits.Theta.Positive.GlobeTest
