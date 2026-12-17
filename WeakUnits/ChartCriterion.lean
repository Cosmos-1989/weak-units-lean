module
public import WeakUnits.WreathCharts

@[expose] public section

/-! # Reconstruction from a family of compatible column labels -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

variable {R : Columns X}

namespace Chart

noncomputable def read (a : Label (cover R) K) : Chart K R where
  obj i hi := a.val (vertex X i hi) (contains_vertex _ _)
  col j :=
    { val := fun g h => a.val (edge j g) (contains_edge _ _ h)
      natural := fun f g h => (a.congr _ _ (up_edge f j g).symm).trans
        (a.natural (up f) _ (contains_edge _ _ h)) }
  left j g h := (a.natural (source _) _ (contains_edge j g h)).symm.trans
    (a.congr _ _ (edge_left j g))
  right j g h := (a.natural (target _) _ (contains_edge j g h)).symm.trans
    (a.congr _ _ (edge_right j g))

theorem ext {p q : Chart K R}
    (u : ∀ i h, p.obj i h = q.obj i h) (v : ∀ j, p.col j = q.col j) : p = q := by
  cases p; cases q
  cases funext fun i => funext (u i)
  cases funext v
  rfl

theorem read_label (p : Chart K R) : read p.label = p :=
  ext p.obj_val fun j => Label.ext (fun g h => p.col_val j g h)

theorem label_read (a : Label (cover R) K) : (read a).label = a := by
  apply Label.ext
  rintro Y _ (⟨i,hi,rfl⟩|⟨j,x,g,k,f,rfl⟩)
  · have h := contains_vertex R (vertex X i hi)
    exact ((read a).values (.node i hi) _).trans (a.natural ((wreath C).last Y) _ h).symm
  exact ((read a).values (.slot j g k f) _).trans (a.natural f _ (contains_edge j g k)).symm

structure Fits (p : Chart K R) (t : K.obj X) : Prop where
  obj : ∀ i hi, K.res (vertex X i hi) t = p.obj i hi
  col : ∀ {x} j (g : C.hom x (X.slot j)) h, K.res (edge j g) t = (p.col j).val g h

theorem fits_iff (p : Chart K R) (t : K.obj X) :
    p.Fits t ↔ sections K (cover R) t = p.label := by
  constructor
  · intro h
    have e : read (sections K (cover R) t) = p :=
      ext h.obj (fun j => Label.ext (fun g k => h.col j g k))
    exact (label_read _).symm.trans (congrArg label e)
  intro h
  exact ⟨fun i hi => (Label.at_eq h _ (contains_vertex _ (vertex X i hi))).trans (p.obj_val i hi),
    fun j g u => (Label.at_eq h _ (contains_edge j g u)).trans (p.col_val _ _ _)⟩

def Unique (K : SetPre (wreath C)) (R : Columns X) :=
  ∀ p : Chart K R, ∃ t, p.Fits t ∧ ∀ u, p.Fits u → u = t

theorem criterion : UniqueOn K (cover R) (full _) ↔ Unique K R := by
  constructor
  · intro k p
    obtain ⟨b,h⟩ := k.onto p.label
    refine ⟨b.point,(p.fits_iff _).mpr ((congrArg (fun a => Label.restr a k.inc)
      b.full_label).trans h),?_⟩
    intro u l
    have g := k.one (yoneda _ u).label b (((p.fits_iff _).mp l).trans h.symm)
    exact (Label.point_yo u).symm.trans (congrArg Label.point g)
  intro k
  apply bij_unique
  · intro t u e
    let p := read (sections K (cover R) t)
    obtain ⟨b,_,h⟩ := k p
    exact (h t ((p.fits_iff _).mpr (label_read _).symm)).trans
      (h u ((p.fits_iff _).mpr (e.symm.trans (label_read _).symm))).symm
  intro a
  obtain ⟨b,h,_⟩ := k (read a)
  exact ⟨b,(((read a).fits_iff _).mp h).trans (label_read a)⟩

theorem globes (S : Support C) :
    StrictSegal (Support.wreathSystem S) K ↔ ∀ X, Unique K (coreColumns S X) := by
  apply forall_congr'
  intro Z
  erw [← criterion,cover_core]

end Chart
end WeakUnits.Theta.Strings
