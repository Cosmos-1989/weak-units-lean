module
public import WeakUnits.ExcisionEquivalence
public import WeakUnits.PresentationDescent

@[expose] public section

/-! # Reflection of nondegeneracy off the old part and transport of the labels -/
namespace WeakUnits.Theta.Attachment.PairMap.Excision
open Site Collapse
noncomputable section
variable {C : Cat} {P Q : SetPre C} {B : Part P} {E : Part Q}
    {f : PairMap E B} (h : f.Excision) {x y : C.Obj} {S : Support C}
    {I : CutMaps.Thin} (D : Presentation S B I)

theorem nondegenerate {s : Q.obj x} (n : Nondegenerate S P (f.map.app s)) :
    Nondegenerate S Q s :=
  fun u m t e => n u m (f.map.app t) ((f.map.natural u t).symm.trans (congrArg f.map.app e))

include h in
theorem preserves_nd {s : Q.obj x} (a : ¬ E.has s) (n : Nondegenerate S Q s) :
    Nondegenerate S P (f.map.app s) := by
  intro y u m t e
  have b : ¬ B.has t := fun r => a (h.old _ ((congrArg B.has e).mp (B.stable u r)))
  obtain ⟨w,l⟩ := h.onto t b
  exact n u m w (h.reflects a u ((congrArg (P.res u) l).trans e))

def baseChart (i : I.Obj) : Fresh B where
  src := D.src i
  label := D.label i
  out v := (D.boundary i (C.unit _)).mp ((congrArg B.has (P.ident _)).mpr v) (S.active_id _)

def chart (i : I.Obj) := h.liftFresh (baseChart D i)

theorem chart_value (i : I.Obj) : f.map.app (h.chart D i).label = D.label i :=
  h.value (baseChart D i)

theorem restrict_chart (i : I.Obj) (u : C.hom x (D.src i)) :
    f.map.app (Q.res u (h.chart D i).label) = P.res u (D.label i) :=
  (f.map.natural u _).trans (congrArg (P.res u) (h.chart_value D i))

theorem through_chart {s : Q.obj x} (a : ¬ E.has s) (i : I.Obj) (u : C.hom x (D.src i)) :
    Q.res u (h.chart D i).label = s ↔ P.res u (D.label i) = f.map.app s :=
  ⟨fun e => (h.restrict_chart D i u).symm.trans (congrArg f.map.app e),
    fun e => h.reflects a u ((congrArg (P.res u) (h.chart_value D i)).trans e)⟩

end
end WeakUnits.Theta.Attachment.PairMap.Excision
