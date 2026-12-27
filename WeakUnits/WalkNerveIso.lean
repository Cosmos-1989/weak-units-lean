module
public import WeakUnits.WalkCoordinates

@[expose] public section

/-! # The pure nerves of the term and walk presentations, with their generators -/
namespace WeakUnits.Cells.Plane.PathCode
open Native Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Native.FreeSource Native.Diagram Rewriting Rewriting.Incidence
noncomputable section
variable {O : Type} {E : (objects O).Ends → Type} {X Y : Shape (theta 0)}

abbrev source (E : (objects O).Ends → Type) := pureNerve (one E)

def toWalk (E : (objects O).Ends → Type) : NatMap (source E) (Pure.nerve (graphOf E)) where
  app := fun {a} => match a with
    | none => fun t => nomatch t
    | some _ => expand
  natural := by
    intro a b f t
    cases b with
    | none => cases t
    | some b =>
      cases a with
      | none => cases f
      | some a =>
        refine strings_ext (X := a.val) (E := E) ?_ ?_
        · intro i h
          exact (expand_node _ _ _).trans (expand_node (X := b.val) (E := E) t _
            ((Hom.outer f.val).bound i h)).symm
        intro i
        exact (expand_edge _ i).trans (expand_read (E := E) (X := b.val) t
          (f.property.1.step i) ((Hom.outer f.val).bound _ i.isLt)
          (Native.String.picked f.val f.property i)).symm

def walkIso (E : (objects O).Ends → Type) : SetIso (source E) (Pure.nerve (graphOf E)) :=
  (toWalk E).iso (by
    rintro (_|a) x y h
    · cases x
    exact expand_inj (X := a.val) (E := E) h) (by
    rintro (_|a) t
    · cases t
    exact expand_surj (E := E) (X := a.val) t)

theorem generator (i : Sigma E) :
    (toWalk E).app ((letters₁ E).letter i) = Pure.letter (graphOf E) i :=
  Subtype.ext (Interval.Chain.single_ext
    ((expand_edge (E := E) (X := (Collapse.topGlobe 1).obj) ((letters₁ E).letter i) (0 : Fin 1)).trans
      ((graphOf E).letter₁_val i).symm))

theorem takes_core (E : (objects O).Ends → Type) :
    (walkIso E).Takes (letters₁ E).core (Pure.core (graphOf E)) := by
  intro a t
  constructor
  · rintro ⟨h,l⟩
    refine ⟨h,fun v => (Pure.generator_iff _ _).mpr ?_⟩
    obtain ⟨i,e⟩ := l v
    exact ⟨i,((toWalk E).natural (principal v) t).symm.trans
      ((congrArg (toWalk E).app e.symm).trans (generator i))⟩
  rintro ⟨h,l⟩
  refine ⟨h,fun v => ?_⟩
  obtain ⟨i,e⟩ := (Pure.generator_iff _ _).mp (l v)
  refine ⟨i,?_⟩
  exact ((walkIso E).left _).symm.trans
    ((congrArg (walkIso E).inv.app ((generator i).trans (e.symm.trans
      ((toWalk E).natural (principal v) t).symm))).trans ((walkIso E).left _))

end
end WeakUnits.Cells.Plane.PathCode
