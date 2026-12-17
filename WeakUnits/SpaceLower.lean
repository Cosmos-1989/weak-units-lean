module
public import WeakUnits.FillSheet
public import WeakUnits.PlaneLower

@[expose] public section

/-! # The zero three-cell locus is exactly the plane nerve pulled back from Θ₂ -/
namespace WeakUnits.Rewriting.Computad
open Interval Theta Stack Enriched Boundary Strict3
variable {P : Rules} {Z : Three P} {C : Computad Z} {X Y : Roof}

theorem project_word (p : (strict Z).Sheet X) (i) :
    C.low.plane.word (p.project.col i) = (C.low.space Z).word (p.col i) :=
  (word₂ (C := C) p.project i).symm.trans
    ((congrArg (free P).reads.word ((threeSource Z).base p.down i.val (i.val+1)
      (Nat.le_succ _) i.isLt)).trans (word₃ (C := C) p i))

namespace Face₃
noncomputable def project (p : C.Face₃ X) : C.Face₂ X.down where
  data := p.sheet.project
  vertex := p.vertex
  legal i := by
    rw [project_word (C := C)]
    exact p.legal i

theorem project_pull (p : C.Face₃ Y) (h : Cell3.count p.sheet.principal = 0) (f : Hom X Y) :
    project (C := C) (Based.res f p) = Based.res (Roof.project f) p.project :=
  Based.ext (p.sheet.project_pull (topLength Z) ((empty_space _).mp h) f) (fun _ _ => rfl)

theorem flat_unique {p q : C.Face₃ X} (h : Cell3.count p.sheet.principal = 0)
    (k : Cell3.count q.sheet.principal = 0) (e : p.project = q.project) : p = q :=
  Based.same (Sheet.flat_ext (p := p.sheet) (q := q.sheet)
    (topLength Z) ((empty_space _).mp h) ((empty_space _).mp k) (congrArg Based.data e))
    0 (Nat.zero_le _) (congrArg (fun s : C.Face₂ X.down => Based.vertex s 0 (Nat.zero_le _)) e)

variable (C X)
noncomputable def flat (p : C.Face₂ X.down) : C.Face₃ X where
  data := Sheet.fill (strict Z) X p.panel
  vertex := p.vertex
  legal i := by
    erw [← project_word (C := C) (Sheet.fill (strict Z) X p.panel) i,Sheet.fill_project]
    exact p.legal i

theorem flat_zero (p : C.Face₂ X.down) : Cell3.count (flat C X p).sheet.principal = 0 :=
  (empty_space _).mpr (Sheet.fill_flat (strict Z) X (topLength Z) p.panel)

theorem flat_project (p : C.Face₂ X.down) : (flat C X p).project = p :=
  Based.ext (Sheet.fill_project (strict Z) X p.panel) (fun _ _ => rfl)

end Face₃

open Site
variable (C)
noncomputable def project₃ : NatMap C.grade₃.lower.asPre
    (C.nerve₂.pull (Reduction.top 2).r) where
  app s := Face₃.project (C := C) s.val
  natural f s := Face₃.project_pull (C := C) s.val s.property f

noncomputable def lowerIso₃ : SetIso C.grade₃.lower.asPre
    (C.nerve₂.pull (Reduction.top 2).r) :=
  C.project₃.iso (fun _ {p q} h => Subtype.ext (Face₃.flat_unique (C := C) p.property q.property h))
    (fun x a => ⟨⟨_,Face₃.flat_zero C x a⟩,Face₃.flat_project C x a⟩)

end WeakUnits.Rewriting.Computad
