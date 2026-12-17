module
public import WeakUnits.SegalRelations

@[expose] public section

/-! # The hom presheaf between two specified objects of a strict nerve -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

noncomputable def arrows (K : SetPre (wreath C)) (a b : K.obj (pt C)) : Part (homs K) where
  has u := src K u = a ∧ dst K u = b
  stable f _ h := ⟨(src_res f _).trans h.1,(dst_res f _).trans h.2⟩

noncomputable abbrev between (K : SetPre (wreath C)) (a b : K.obj (pt C)) :=
  (arrows K a b).asPre

theorem strict_between (h : StrictSegal S.wreathSystem K) (c : ConstantOn S)
    (a b : K.obj (pt C)) : StrictSegal S (between K a b) := by
  intro x
  have u := hom_strict c h x
  apply bij_unique
  · intro p q e
    exact Subtype.ext (u.separated (fun f k => congrArg Subtype.val (Label.at_eq e f k)))
  intro p
  obtain ⟨q,e⟩ := u.onto (p.post (arrows K a b).embed)
  have res {y} (f : C.hom y x) k : (homs K).res f q.point = (p.val f k).val :=
    (q.repr f).trans (Label.at_eq e f k)
  refine ⟨⟨q.point,?_⟩,Label.ext fun f k => Subtype.ext (res f k)⟩
  obtain ⟨_,f,k⟩ := core_point c x
  exact ⟨(src_res f q.point).symm.trans
    ((congrArg (src K) (res f k)).trans (p.val f k).property.1),
    (dst_res f q.point).symm.trans
    ((congrArg (dst K) (res f k)).trans (p.val f k).property.2)⟩

variable {a b d e : K.obj (pt C)} (s : Spine K)

noncomputable def compose (p : (between K a b).obj x) (q : (between K b d).obj x) :
    (between K a d).obj x :=
  let h := p.property.2.trans q.property.1.symm
  ⟨product s p.val q.val, (product_src s h).trans p.property.1, (product_dst s h).trans q.property.2⟩

theorem compose_res (u : C.hom y x)
    (p : (between K a b).obj x) (q : (between K b d).obj x) :
    (between K a d).res u (compose s p q) =
      compose s ((between K a b).res u p) ((between K b d).res u q) :=
  Subtype.ext (product_pull s u (p.property.2.trans q.property.1.symm))

theorem compose_assoc (p : (between K a b).obj x) (q : (between K b d).obj x)
    (r : (between K d e).obj x) : compose s (compose s p q) r = compose s p (compose s q r) :=
  Subtype.ext (product_assoc s (p.property.2.trans q.property.1.symm)
    (q.property.2.trans r.property.1.symm))

end WeakUnits.Theta.Strings
