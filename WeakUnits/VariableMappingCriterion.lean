module
public import WeakUnits.VariableMappingFibration

@[expose] public section

/-! # A characterization by lifting on the exact complex of maps with fixed boundary -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {V : Sub H} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X}
namespace FixedMaps
variable {d : PartialMap U Y} (e : l.post p = d)

theorem uniform_iff : Uniform p l ↔ TrivialFibration (push e) := by
  refine ⟨of_uniform e,?_⟩
  intro h D A a b v w
  have left : Fixed (terminate X) l (terminate K).partial a := ⟨v,fun _ _ => rfl⟩
  let c := curry a left
  have right {m} (t : D.obj m) (s : K.obj m) r : b.val (t,s) trivial = d.val s r :=
    (val_eq w (t,s) (.inr r)).symm.trans
      ((congrArg p.app (v t s r)).trans (val_eq e s r))
  let u : Map D (maps d) := extendMap b right (fun _ => rfl)
  have g : c.post (push e) = u.partial.restr (inc A) :=
    PartialMap.ext fun t r => Subtype.ext (Map.ext fun z =>
      val_eq w (D.act z.2 t,z.1) (.inl (A.stable z.2 r)))
  obtain ⟨s,j,k⟩ := h (inc A) c u.partial g
  refine ⟨uncurry s.global,?_,?_⟩
  · apply PartialMap.ext
    rintro n ⟨t,y⟩ (r|r)
    · exact (congrArg (fun z => evaluate z y) (val_eq j t r)).trans (curry_value a left t r y)
    exact (((s.val t trivial).property y (Arrow.ident _)).1 r).trans (v t y r).symm
  apply PartialMap.ext
  rintro n ⟨t,y⟩ _
  exact (congrArg (fun z => evaluate z y) (val_eq k t trivial)).trans
    (b.val_eq _ _ (congrArg (fun z => (z,y)) (D.ident t)))
end FixedMaps

end WeakUnits.Pasting.Fillers
