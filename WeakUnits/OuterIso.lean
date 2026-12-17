module
public import WeakUnits.OuterEnrichment

@[expose] public section

/-! # The strict outer nerve comparison in both directions -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

open Interval Interval.Enriched
variable (s : Spine K) (u : ∀ x y, Nonempty (C.hom x y))

theorem column_mul (A : Enriched C) (f : Hom X Y) (i : Fin X.len) :
    mul (column X i) f = ray (A.pick f i) _ _
      (f.outer.mono _ _ (Nat.le_of_lt i.isLt) i.isLt (Nat.le_succ _)) (f.outer.bound _ i.isLt) := by
  refine Hom.ext (arrow_ext rfl rfl) ?_
  intro j k h l
  obtain ⟨b,c,d⟩ := split_cross (f := (column X i).outer) (g := f.outer) h
  obtain rfl := edge_unique i c
  exact (component (column X i) f j i k c d h).trans ((C.left _).trans (A.picked f d).symm)

theorem panel_res (f : Hom X Y) (t : K.obj Y) :
    toPanel s u (K.res f t) = (toPanel s u t).res f := by
  refine Panel.ext (fun i hi => (K.comp _ _ _).trans
    (congrArg (fun g => K.res g t) (vertex_mul f i hi))) ?_
  intro i
  let A := category s u
  change K.res (column X i) (K.res f t) = (((toPanel s u t).along (A.pick f i)).res f.outer).edge i
  erw [along_eq]
  exact (K.comp _ _ _).trans (congrArg (fun g => K.res g t) (column_mul A f i))

noncomputable def toNerve : NatMap K (category s u).nerve where
  app := toPanel s u
  natural := panel_res s u

theorem panel_one (X) : Function.Injective (@(toNerve s u).app X) :=
  fun {_ _} e => Spine.one s (congrArg (toStrip s u) e)

theorem panel_onto (X) (p : (category s u).Panel X) : ∃ t, (toNerve s u).app t = p := by
  refine ⟨s.build (toStrip s u p),Panel.ext ?_ ?_⟩
  · exact s.obj _
  exact s.col _

noncomputable def iso : SetIso K (category s u).nerve :=
  SetIso.ofBijective (toNerve s u) (panel_one s u) (panel_onto s u)

end WeakUnits.Theta.Strings
