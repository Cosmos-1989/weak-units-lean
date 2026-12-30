module
public import WeakUnits.ExcisionReductions

@[expose] public section

/-! # Transport of a presentation and its proper parts across excision -/
namespace WeakUnits.Theta.Attachment.PairMap.Excision
open Site Collapse
noncomputable section
variable {C : Cat} {P Q : SetPre C} {B : Part P} {E : Part Q}
    {f : PairMap E B} (h : f.Excision) {x y : C.Obj} {S : Support C}
    {I : CutMaps.Thin} (D : Presentation S B I)

theorem covers_chart {s : Q.obj x} (a : ¬ E.has s) (i : I.Obj)
    (e : (⟨D.src i,D.label i⟩ : Σ y, P.obj y) = ⟨x,f.map.app s⟩) :
    (⟨D.src i,(h.chart D i).label⟩ : Σ y, Q.obj y) = ⟨x,s⟩ := by
  have eq : baseChart D i = h.forward.obj ⟨x,s,a⟩ := by
    have eq' : ∀ (u v : Fresh B), (⟨u.src,u.label⟩ : Σ y, P.obj y) =
        ⟨v.src,v.label⟩ → u = v := by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ v
      cases v
      rfl
    exact eq' _ _ e
  exact congrArg (fun w : Fresh E => (⟨w.src,w.label⟩ : Σ y, Q.obj y))
    ((congrArg h.liftFresh eq).trans (h.to_from ⟨x,s,a⟩))

def presentation : Presentation S E I where
  rank := D.rank
  depth := D.depth
  bound := D.bound
  order := D.order
  src := D.src
  label i := (h.chart D i).label
  nonglobe := D.nonglobe
  preserves i {_} u n := nondegenerate (f := f)
    ((congrArg (Nondegenerate S P) (h.restrict_chart D i u)).mpr (D.preserves i u n))
  boundary i {_} u := by
    rw [← D.boundary i u,← h.restrict_chart D i u]
    exact ⟨f.carry _,h.old _⟩
  refines i j := (D.refines i j).trans
    (exists_congr fun u => ((h.through_chart D (h.chart D i).out j u).trans
      (by rw [h.chart_value]; exact Iff.rfl)).symm)
  thin i {_} _ n a u v e d :=
    D.thin i _ (h.preserves_nd a n) (fun t => a (h.old _ t)) u v
      ((h.through_chart D a i u).mp e) ((h.through_chart D a i v).mp d)
  cover {_} s n a g := by
    obtain ⟨i,z⟩ := D.cover _ (h.preserves_nd a n) (fun t => a (h.old _ t)) g
    exact ⟨i,h.covers_chart D a i z⟩
  initial {_} s n a g i := by
    obtain ⟨u,z⟩ := D.initial _ (h.preserves_nd a n) (fun t => a (h.old _ t)) g i
    exact ⟨u,(h.through_chart D a i u).mpr z⟩

end
end WeakUnits.Theta.Attachment.PairMap.Excision
