module
public import WeakUnits.CoarsestPartitions
public import WeakUnits.RemoveInitial

@[expose] public section

/-! # Recovering a full subcategory from a projection with an initial section -/

namespace WeakUnits.Cutting
open Join CutMaps
noncomputable section
variable {E : Type} {R : E → E → Prop} {P Q : E → Prop} {I B J : Thin}

/-- The chosen object over each base is initial among all objects lying
over refinements of that base. Its image is the given predicate. -/
structure BaseSection (I B : Thin) (P : I.Obj → Prop) where
  project : Map I B
  lift : Map B I
  retract : ∀ b, project.app (lift.app b) = b
  adjoint : ∀ b x, I.le (lift.app b) x ↔ B.le b (project.app x)
  image : ∀ x, P x ↔ lift.app (project.app x) = x

namespace BaseSection
variable {A : I.Obj → Prop} (U : BaseSection I B A)

theorem lands (b : B.Obj) : A (U.lift.app b) :=
  (U.image _).mpr (congrArg U.lift.app (U.retract b))

theorem counit (x : I.Obj) : I.le (U.lift.app (U.project.app x)) x :=
  (U.adjoint _ _).mpr (B.refl _)

theorem reflects (b c : B.Obj) : I.le (U.lift.app b) (U.lift.app c) ↔ B.le b c := by
  rw [U.adjoint,U.retract]

theorem first (b : B.Obj) : I.First (U.lift.app b) ↔ B.First b :=
  ⟨fun h _ => (U.reflects _ _).mp (h _),fun h _ => (U.adjoint _ _).mpr (h _)⟩

def identify : OrderIso (sub I A) B where
  to p := U.project.app p.val
  reflect p _ := ⟨U.project.mono,fun h =>
    I.trans (show I.le p.val (U.lift.app (U.project.app p.val)) from
      ((U.image _).mp p.property).symm ▸ I.refl p.val) ((U.adjoint _ _).mpr h)⟩
  inj := fun {p q} e => Subtype.ext (((U.image _).mp p.property).symm.trans
    ((congrArg U.lift.app e).trans ((U.image _).mp q.property)))
  onto b := ⟨⟨_,U.lands b⟩,U.retract b⟩

theorem first_iff (x : I.Obj) (h : A x) : I.First x ↔ B.First (U.project.app x) :=
  (iff_of_eq (congrArg I.First ((U.image _).mp h).symm)).trans (U.first _)

def punctured (R : I.Obj → Prop) (k : ∀ p, A p → (R p ↔ ¬ I.First p)) :
    OrderIso (sub I (fun x => A x ∧ R x)) B.rest where
  to p := ⟨U.project.app p.val,(not_congr (U.first_iff p.val p.property.1)).mp
    ((k _ p.property.1).mp p.property.2)⟩
  reflect p q := U.identify.reflect ⟨p.val,p.property.1⟩ ⟨q.val,q.property.1⟩
  inj := by
    intro p q e
    have r : (⟨p.val,p.property.1⟩ : Subtype A) = ⟨q.val,q.property.1⟩ :=
      U.identify.inj (congrArg Subtype.val e)
    exact Subtype.ext (congrArg (fun a : Subtype A => a.val) r)
  onto b := ⟨⟨_,U.lands b.val,(k _ (U.lands b.val)).mpr
    ((not_congr (U.first b.val)).mpr b.property)⟩,Subtype.ext (U.retract b.val)⟩

def along (e : OrderIso J I) (D : J.Obj → Prop) (k : ∀ y, D y ↔ A (e.to y)) :
    BaseSection J B D where
  project := thenMap e.forward U.project
  lift := thenMap U.lift e.backward
  retract b := (congrArg U.project.app (e.right _)).trans (U.retract b)
  adjoint b y := by
    change J.le (e.inv (U.lift.app b)) y ↔ _
    rw [e.reflect,e.right,U.adjoint]
    rfl
  image y := by
    rw [k,U.image]
    exact ⟨fun p => (congrArg e.inv p).trans (e.left y),
      fun p => (e.right _).symm.trans (congrArg e.to p)⟩

end BaseSection

end
end WeakUnits.Cutting
