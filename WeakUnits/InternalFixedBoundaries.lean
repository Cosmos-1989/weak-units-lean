module
public import WeakUnits.StrictRealizedDiagrams

@[expose] public section

/-! # Fibres over parallel pairs in an actual strict four-category -/
namespace WeakUnits.StrictTower.Globes.Boundary
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
noncomputable section
variable {B B' : (strict 3).Obj} {A A' : (strict 4).Obj}

abbrev Low (B : (strict 3).Obj) (A : (strict 4).Obj) :=
  SetIso (N (n := 3) B) ((N (n := 4) A).pull (Reduction.top 3).i)

def include₃ (s : Low B A) (v : TopCells 3 B) : (cells 4 3).obj A :=
  (globular 4 3).read (s.to.app (x := (topGlobe 3).obj) ((globular 3 3).name v))

def project₃ (s : Low B A) (v : (cells 4 3).obj A) : TopCells 3 B :=
  (globular 3 3).read (s.inv.app (x := (topGlobe 3).obj) ((globular 4 3).name v))

theorem project_include (s : Low B A) (v : TopCells 3 B) :
    project₃ s (include₃ s v) = v := by
  erw [project₃,include₃,Reading.name_read,s.left,Reading.read_name]

theorem include_project (s : Low B A) (v : (cells 4 3).obj A) :
    include₃ s (project₃ s v) = v := by
  erw [include₃,project₃,Reading.name_read,s.right,Reading.read_name]

abbrev Between (s : Low B A) (p : Ends B) :=
  {a : TopCells 4 A // ∀ e, side 4 3 e A a = include₃ s (p.cell e)}

namespace Realized
variable {K : SetPre (theta 4)} (X : Realized K)
    (j : SetIso (N (n := 3) B) (K.pull (Reduction.top 3).i)) (p : Ends B)

def lower : Low B X.obj := j.trans (X.iso.pull (Reduction.top 3).i)

theorem between_iff (v : K.obj (topGlobe 4).obj) (e : Bool) :
    side 4 3 e X.obj (X.eval 4 v) = include₃ (X.lower j) (p.cell e) ↔
      K.res ((topRim 3).face e) v = j.to.app (p.pair.side e) := by
  have t : include₃ (X.lower j) (p.cell e) = X.eval 3 (j.to.app (p.pair.side e)) := rfl
  erw [t,X.eval_side,rim₄]
  exact (X.eval_inj 3).eq_iff

def fill (v : TopPair.Cells K j p.pair) : Between (X.lower j) p :=
  ⟨X.eval 4 v.val,fun e => (X.between_iff j p v.val e).mpr (v.property e)⟩

def cut (v : Between (X.lower j) p) : TopPair.Cells K j p.pair :=
  ⟨X.extract 4 v.val,fun e => (X.between_iff j p _ e).mp
    ((congrArg (side 4 3 e X.obj) (X.eval_extract 4 v.val)).trans (v.property e))⟩

theorem cut_fill (v : TopPair.Cells K j p.pair) : X.cut j p (X.fill j p v) = v :=
  Subtype.ext (X.extract_eval 4 _)

theorem fill_cut (v : Between (X.lower j) p) : X.fill j p (X.cut j p v) = v :=
  Subtype.ext (X.eval_extract 4 _)

end Realized

end
end WeakUnits.StrictTower.Globes.Boundary
