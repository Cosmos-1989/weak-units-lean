module
public import WeakUnits.ChartLifting

@[expose] public section

/-! # The extension criterion in coordinates of a wreath chart -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap Sub KanFibration)
variable {Z : Simp} {U V₁ : Sub K} {i : Pasting.Below U V₁}

variable {X : Pre (wreath C)} {A : Boundary (restrict W.step X) Z} {S : Support C}
    {R : Shape C} {J : Columns R}

theorem restrict_chart (i : Pasting.Below U V₁)
    (a : PartialMap U (X.obj R)) (p : Chart (power X V₁) J)
    (v : ∀ j hj, (p.obj j hj).restr i = a.post (X.act (vertex R j hj)))
    (w : ∀ {y} j (f : C.hom y (R.slot j)) k,
        ((p.col j).val f k).restr i = a.post (X.act (edge j f))) :
    p.label.post (test X i) = sections (power X U) (Strings.cover J) a := by
  have r : Chart.read (p.label.post (test X i)) =
      Chart.read (sections (power X U) (Strings.cover J) a) :=
    Chart.ext (fun j hj => (congrArg (test X i).app (p.obj_val j hj)).trans (v _ _))
      fun j => Label.ext (fun f k =>
        (congrArg (test X i).app (p.col_val j f k)).trans (w _ _ _))
  exact (Chart.label_read _).symm.trans ((congrArg Chart.label r).trans (Chart.label_read _))

theorem Tests.charts {c : Prop} (g : Tests A S.wreathSystem c) (s : ∀ j, S.Supported (J j))
    (i : Pasting.Below U V₁)
    (k : Vertical.Anodyne (Pasting.inside U V₁) ∨ c ∧ (∀ j, Below (S.core (R.slot j)) (J j)))
    (a : PartialMap U (X.obj R)) (p : Chart (power X V₁) J) (b : PartialMap V₁ Z)
    (e : a.post (A.proj R) = b.restr i)
    (h : ∀ j hj, (p.obj j hj).post (A.proj (pt C)) = b)
    (v : ∀ j hj, (p.obj j hj).restr i = a.post (X.act (vertex R j hj)))
    (w : ∀ {y} j (f : C.hom y (R.slot j)) l,
        ((p.col j).val f l).restr i = a.post (X.act (edge j f))) :
    ∃ t : PartialMap V₁ (X.obj R), t.restr i = a ∧ t.post (A.proj R) = b ∧ p.Fits t := by
  have z := g.fill (Strings.cover J) (supported_columns S J s) i
    (k.imp_right fun e => ⟨e.1,core_columns S J e.2⟩)
  obtain ⟨t,u,v,f⟩ := z a p.label b e (g.over_chart p b h) (restrict_chart i a p v w)
  exact ⟨t,u,v,(p.fits_iff _).mpr f⟩

end
end Boundary
end Positive
end WeakUnits.Theta
