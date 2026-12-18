module
public import WeakUnits.ChartEndpoints

@[expose] public section

/-! # Assembly of the core lifting condition from the outer spine and the suspended cores -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap)
variable {Z : Simp}

open Pasting (StringDiagram SimpIso KanFibration KanObject TrivialFibration HEquiv Sub)
open Pasting.Over.Fields (Record)
variable {X Y : Pre (wreath C)} {R : Shape C} {U V₁ : Sub K} {i : Pasting.Below U V₁}
    {A : Boundary (restrict W.step X) Z} {S : Support C} {J : Columns R}

namespace Core
variable (p : Chart (power X V₁) J) (b : PartialMap V₁ Z)
    (h : ∀ j hj, (p.obj j hj).post (A.proj (pt C)) = b)
    (a : PartialMap U (X.obj R))
    (v : ∀ j hj, (p.obj j hj).restr i = a.post (X.act (vertex R j hj)))

include h v in
theorem chart (sp : A.Spinal R)
    (inner : ∀ j, Fills (X := under X) A.suspended (J j) i)
    (g : a.post (A.proj R) = b.restr i)
    (l : ∀ {y} j (f : C.hom y (R.slot j)) k,
        ((p.col j).val f k).restr i = a.post (X.act (edge j f))) :
    ∃ t : PartialMap V₁ (X.obj R), t.restr i = a ∧ t.post (A.proj R) = b ∧ p.Fits t := by
  have u (j : Fin R.len) := inner j (a.post (X.act (column R j))) (p.col j) (pairs p b h j)
    (pairs_restr p b h a v j) (fun f k => pairs_over p b h j f k)
    (Label.ext fun f k => (l j f k).trans (Strip.on_edge (K := power X U) a j f))
  let q := fun j => (u j).choose
  have z := fun j => (u j).choose_spec
  let e := fun j => (z j).2.1
  obtain ⟨t,c,d⟩ := sp i a (assembled p b h q e) (agrees p b h a v q e (fun j => (z j).1) g)
  refine ⟨t,c,PartialMap.ext fun x w => congrArg (fun y => Record.key (Record.key y))
    (Pasting.val_eq d x w),?_⟩
  refine ⟨fun j hj => (strip_obj_restr (i := fun _ k => k) (assembled p b h q e) d j hj).symm,?_⟩
  intro y j f k
  have r : t.post (X.act (column R j)) = q j :=
    PartialMap.ext fun x w => congrArg (fun a => Record.item a j) (Pasting.val_eq d x w)
  exact (Strip.on_edge (K := power X V₁) t j f).trans
    ((congrArg ((homs (power X V₁)).res f) r).trans (Label.at_eq (z j).2.2 f k))

theorem covered (sp : A.Spinal R) (inner : ∀ j, Fills (X := under X) A.suspended (J j) i) :
    Fills A (Strings.cover J) i := by
  intro a p b g l e
  let q := Chart.read p
  have v (j hj) : (q.obj j hj).restr i = a.post (X.act (vertex R j hj)) :=
    Label.at_eq e _ (contains_vertex J _)
  have w {y} (j) (f : C.hom y (R.slot j)) (k) :
      ((q.col j).val f k).restr i = a.post (X.act (edge j f)) :=
    Label.at_eq e _ (contains_edge j f k)
  obtain ⟨t,c,d,u⟩ := chart q b (A := A) (fun j hj => l (vertex R j hj) (contains_vertex _ _))
    a v sp inner g w
  exact ⟨t,c,d,((q.fits_iff t).mp u).trans (Chart.label_read p)⟩

end Core
end
end Boundary
end Positive
end WeakUnits.Theta
