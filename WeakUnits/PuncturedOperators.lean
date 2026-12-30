module
public import WeakUnits.PresentationDescent
public import WeakUnits.ProperParts

@[expose] public section

/-! # The canonical transition maps on nondegenerate punctured presentations -/
namespace WeakUnits.Theta.Presentation
open Site CutMaps CutMaps.Nerve Descent
open Pasting (Simp Arrow)
noncomputable section
variable {C : Cat} {S : Support C} {X : SetPre C} {A : Part X} {I : Thin}
    (D : Presentation S A I) (H : Collapse C S) {m n k : Nat} {x y z : C.Obj}

theorem fresh (i : I.Obj) : ¬ A.has (D.label i) := by
  intro h
  exact (D.boundary i _).mp (A.stable (C.unit _) h) (S.active_id _)

variable {i j l : I.Obj}

def operator (u : I.le i j) := ((D.refines i j).mp u).choose

theorem value (u : I.le i j) : X.res (D.operator u) (D.label j) = D.label i :=
  ((D.refines i j).mp u).choose_spec

include H in
theorem canonical (u : I.le i j) (f : C.hom (D.src i) (D.src j))
    (e : X.res f (D.label j) = D.label i) : D.operator u = f :=
  D.unique H j _ _ ((D.value u).symm ▸ D.fresh i) ((D.value u).trans e.symm)

include H in
theorem operator_id (i : I.Obj) : D.operator (I.refl i) = C.unit (D.src i) :=
  D.canonical H _ _ (X.ident _)

include H in
theorem operator_comp (u : I.le i j) (v : I.le j l) :
    C.mul (D.operator u) (D.operator v) = D.operator (I.trans u v) := by
  symm
  apply D.canonical H
  rw [← X.comp,D.value,D.value]

theorem onward (u : I.le i j) (s : X.obj x) (h : D.through s i) : D.through s j := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨C.mul f (D.operator u),by rw [← X.comp,D.value]⟩

theorem restrict (f : C.hom x y) (s : X.obj y) (h : D.through s i) :
    D.through (X.res f s) i := by
  obtain ⟨d,rfl⟩ := h
  exact ⟨C.mul f d,(X.comp _ _ _).symm⟩

end
end WeakUnits.Theta.Presentation
