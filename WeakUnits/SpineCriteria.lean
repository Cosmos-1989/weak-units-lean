module
public import WeakUnits.ChartCriterion

@[expose] public section

/-! # The ordinary outer spine condition for a presheaf on a wreath product -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

structure Strip (K : SetPre (wreath C)) (X : Shape C) where
  obj : ∀ i, i ≤ X.len → K.obj (pt C)
  col : ∀ j, (homs K).obj (X.slot j)
  left : ∀ j, src K (col j) = obj j.val (Nat.le_of_lt j.isLt)
  right : ∀ j, dst K (col j) = obj (j.val+1) j.isLt

namespace Strip

theorem ext {p q : Strip K X} (h : ∀ i hi, p.obj i hi = q.obj i hi)
    (k : ∀ j, p.col j = q.col j) : p = q := by
  cases p; cases q
  cases funext fun i => funext (h i)
  cases funext k
  rfl

noncomputable def read (K : SetPre (wreath C)) {X : Shape C} (t : K.obj X) : Strip K X where
  obj i hi := K.res (vertex X i hi) t
  col j := K.res (column X j) t
  left j := (K.comp _ _ _).trans (congrArg (fun f => K.res f _) (edge_left j _))
  right j := (K.comp _ _ _).trans (congrArg (fun f => K.res f _) (edge_right j _))

theorem on_edge (t : K.obj X) (j) (g : C.hom x (X.slot j)) :
    K.res (edge j g) t = (homs K).res g ((read K t).col j) :=
  (congrArg (fun f => K.res f t) (up_column j g).symm).trans (K.comp _ _ _).symm

noncomputable def chart (p : Strip K X) (R : Columns X) : Chart K R where
  obj := p.obj
  col j := (yoneda (homs K) (p.col j)).label.restr (top _)
  left j g _ := (src_res g (p.col j)).trans (p.left j)
  right j g _ := (dst_res g (p.col j)).trans (p.right j)

theorem at_chart (t : K.obj X) (R : Columns X) : ((read K t).chart R).Fits t :=
  ⟨fun _ _ => rfl,fun j g _ => on_edge t j g⟩

theorem full_iff (p : Strip K X) (t : K.obj X) :
    (p.chart (allColumns X)).Fits t ↔ read K t = p := by
  constructor
  · intro h
    exact ext h.obj fun j => (h.col j (C.unit _) trivial).trans ((homs K).ident _)
  intro h
  rw [← h]
  exact at_chart _ _

end Strip

def Spine (K : SetPre (wreath C)) :=
  ∀ X : Shape C, ∀ p : Strip K X, ∃ t : K.obj X, Strip.read K t = p ∧
    ∀ u, Strip.read K u = p → u = t

theorem spine (s : StrictSegal (Support.wreathSystem S) K) : Spine K := by
  intro X p
  obtain ⟨t,h,k⟩ := Chart.criterion.mp (horizontal_strict s X) (p.chart _)
  exact ⟨t,(p.full_iff t).mp h,fun u g => k u ((p.full_iff u).mpr g)⟩

namespace Spine
variable (s : Spine K)

include s in
theorem one {a b : K.obj X} (h : Strip.read K a = Strip.read K b) : a = b := by
  obtain ⟨_,_,w⟩ := s X (Strip.read K b)
  exact (w a h).trans (w b rfl).symm

noncomputable def build (s : Spine K) (p : Strip K X) := (s X p).choose

theorem read (p : Strip K X) : Strip.read K (s.build p) = p := (s X p).choose_spec.1

theorem obj (p : Strip K X) (i hi) :
    K.res (vertex X i hi) (s.build p) = p.obj i hi :=
  congrArg (fun v => Strip.obj v i hi) (s.read p)

theorem col (p : Strip K X) (j) : K.res (column X j) (s.build p) = p.col j :=
  congrArg (fun v => Strip.col v j) (s.read p)

end Spine
end WeakUnits.Theta.Strings
