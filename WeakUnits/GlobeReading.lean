module
public import WeakUnits.ComputadWeight

@[expose] public section

/-! # A globe label is determined by the composite and its initial object -/
namespace WeakUnits.Interval
open Theta Collapse

theorem Chain.single_ext {C : Type} {A : Category C} {p q : Chain A 1}
    (h : p.total = q.total) : p = q := by
  apply Chain.eq_edge _ (congrArg A.src h)
  intro i
  have e : i = ⟨0,by decide⟩ := Fin.ext (by omega)
  subst i
  exact h

theorem Stack.Label.globe_ext {C : Type} {A B : Category C} {T : Stack A B}
    {p q : Label T (topGlobe 2).obj} (h : p.base.total = q.base.total) : p = q := by
  have e : p.base = q.base := Chain.single_ext h
  refine Enriched.Panel.ext ?_ ?_
  · intro i hi
    rw [← p.base_vertex,← q.base_vertex,e]
  intro i
  exact Chain.single_ext (p := p.string i) (q := q.string i)
    ((p.base_edge i).symm.trans ((congrArg (fun b => Chain.edge b i) e).trans (q.base_edge i)))

end WeakUnits.Interval

namespace WeakUnits.Rewriting
open Theta Collapse Interval Enriched Boundary Stack Strict3

theorem Strict3.Sheet.globe_ext {E : Type} {M : Strict3 E}
    {p q : M.Sheet (topGlobe 3).obj} (h : p.principal = q.principal) : p = q := by
  have e : p.down = q.down := Label.globe_ext h
  refine Panel.ext (fun _ _ => rfl) ?_
  intro i
  have k : (p.side i).base = (q.side i).base :=
    congrArg (fun x : Label M.high.stack (topGlobe 2).obj => x.col i) e
  exact Label.globe_ext (p := p.side i) (q := q.side i) (congrArg Chain.total k)

namespace Computad
variable {P : Rules} {Z : Three P} {C : Computad Z} {X : Stack.Board} {Y : Roof}

abbrev Globe₂ (C : Computad Z) := C.Face₂ (topGlobe 2).obj
abbrev Globe₃ (C : Computad Z) := C.Face₃ (topGlobe 3).obj

noncomputable def Face₂.read (p : C.Face₂ X) : C.Globe₂ := total (X := C.nerve₂) p
noncomputable def Face₃.read (p : C.Face₃ Y) : C.Globe₃ := total (X := C.nerve₃) p

theorem Face₂.value (p : C.Face₂ X) :
    p.read.panel.base.total = p.panel.base.total :=
  p.panel.principal ((topGlobe 2).active X)

theorem Face₃.value (p : C.Face₃ Y) :
    p.read.sheet.principal = p.sheet.principal :=
  p.sheet.principal_pull ((topGlobe 3).active Y)

theorem Face₂.start (p : C.Face₂ X) : p.read.src = p.src :=
  Based.src_active (q := p) (f := (topGlobe 2).arrow X) ((topGlobe 2).active X).1

theorem Face₃.start (p : C.Face₃ Y) : p.read.src = p.src :=
  Based.src_active (q := p) (f := (topGlobe 3).arrow Y) ((topGlobe 3).active Y).1

theorem Face₂.criterion (p : C.Face₂ X) (r : C.Globe₂) :
    p.read = r ↔ p.src = r.src ∧ p.panel.base.total = r.principal.val := by
  constructor
  · intro h
    subst r
    exact ⟨p.start.symm,p.value.symm⟩
  rintro ⟨k,e⟩
  exact Based.same (Label.globe_ext (p.value.trans e)) 0 (Nat.zero_le _) (p.start.trans k)

theorem Face₃.criterion (p : C.Face₃ Y) (r : C.Globe₃) :
    p.read = r ↔ p.src = r.src ∧ p.sheet.principal = r.principal.val := by
  constructor
  · intro h
    subst r
    exact ⟨p.start.symm,p.value.symm⟩
  rintro ⟨k,e⟩
  exact Based.same (Sheet.globe_ext (p.value.trans e)) 0 (Nat.zero_le _) (p.start.trans k)

end Computad
end WeakUnits.Rewriting
