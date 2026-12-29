module
public import WeakUnits.DependentCurrying

@[expose] public section

/-! # The lifting adjunction for a fibrewise operation and an inverse image -/
namespace WeakUnits.Pasting.Frobenius
open Theta (times)
open Cylinder (const)
open PathObject Horn
open Fillers (inc)
noncomputable section
variable {A B C T E X Y Z : Simp} {U R : Sub T} {n m k : Nat}
variable {p : Map E B} {b : Map T B}

theorem curry_inj {a c : PartialMap (over b p U) X} (e : curry a = curry c) : a = c := by
  refine (uncurry_curry a).symm.trans (Eq.trans ?_ (uncurry_curry c))
  exact PartialMap.ext fun z h => Operation.value_eq (val_eq e z.fst h) z.snd z.meet z.meet

theorem lifting (q : Map X Y) :
    Lifts (applyMap p q) (inc U) ↔ ∀ b : Map T B, Lifts q (inc (over b p U)) := by
  constructor
  · intro h b a c e
    have k : (curry a).post (applyMap p q) =
        (curry (b := b) (p := p) (U := full T) c).restr (inc U) :=
      congrArg (fun z => curry (b := b) (p := p) (U := U) z) e
    obtain ⟨z,r,s⟩ := h _ _ k
    have l : z.post (proj p X) = b.partial.restr (inc (full T)) :=
      PartialMap.ext fun x g => congrArg Operation.base (val_eq s x g)
    have v := curry_uncurry z l
    refine ⟨uncurry b z l,curry_inj ?_,curry_inj (b := b) (p := p) (U := full T) ?_⟩
    · exact (congrArg (fun w => PartialMap.restr w (inc U)) v).trans r
    exact (congrArg (fun w => PartialMap.post w (applyMap p q)) v).trans s
  intro h a c e
  let b := (c.post (proj p Y)).global
  have l : a.post (proj p X) = b.partial.restr (inc U) :=
    PartialMap.ext fun x g => congrArg Operation.base (val_eq e x g)
  have k : (uncurry b a l).post q =
      (uncurry b c rfl).restr (inc (over b p U)) :=
    PartialMap.ext fun z w =>
      Operation.value_eq (val_eq e z.fst w) z.snd ((val_eq l _ _).trans z.meet) z.meet
  obtain ⟨z,r,s⟩ := h b _ _ k
  exact ⟨curry (b := b) (p := p) (U := full T) z,
    (congrArg (fun x => curry (b := b) (p := p) (U := U) x) r).trans (curry_uncurry _ l),
    (congrArg (fun x => curry (b := b) (p := p) (U := full T) x) s).trans
      (curry_uncurry (b := b) c rfl)⟩

end
end WeakUnits.Pasting.Frobenius
