module
public import WeakUnits.StrictCoverComposition
public import WeakUnits.PrescribedRealizationSpans

@[expose] public section

/-! # Strict pullbacks along cellular covers in the recursive source -/
namespace WeakUnits.Cells.DefinitionSeven
open Theta.Indexed (CoversAll)
open Native.FourNerve
noncomputable section
variable {A B C D : source.Obj}

structure Pullback (p : source.Hom A C) (q : source.Hom B C) where
  src : source.Obj
  fst : source.Hom src A
  snd : source.Hom src B
  comm : source.mul fst p = source.mul snd q
  covers : CoversAll fst.val
  covers_right : CoversAll p.val → CoversAll snd.val
  lift : ∀ {E : source.Obj} (a : source.Hom E A) (b : source.Hom E B),
    source.mul a p = source.mul b q →
    ∃ u : source.Hom E src, source.mul u fst = a ∧ source.mul u snd = b
  unique : ∀ {E : source.Obj} {a b : source.Hom E src},
    source.mul a fst = source.mul b fst → source.mul a snd = source.mul b snd → a = b

def pullback (p : source.Hom A C) (q : source.Hom B C) (e : CoversAll q.val) :
    Pullback p q := by
  let P := BaseChange.product p.val q.val
  let T : source.Obj := ⟨P.src,(P.covers e).recursive A.property⟩
  let l : source.Hom T A := ⟨P.fst,(T.property.upTo_iff_unital _ _).mpr (P.covers e).unital⟩
  let r : source.Hom T B :=
    ⟨P.snd,(T.property.upTo_iff_unital _ _).mpr (P.unital p.property.unital e)⟩
  refine ⟨T,l,r,Subtype.ext P.comm,P.covers e,P.covers_right,?_,?_⟩
  · intro E a b h
    obtain ⟨u,f,g⟩ := P.lift a.val b.val (congrArg Subtype.val h)
    have w : StrictMap.Unital u := P.lift_unital e (f.symm ▸ a.property.unital)
    exact ⟨⟨u,(E.property.upTo_iff_unital _ _).mpr w⟩,Subtype.ext f,Subtype.ext g⟩
  · intro E a b h k
    exact Subtype.ext (P.unique (a := a.val) (b := b.val)
      (congrArg Subtype.val h) (congrArg Subtype.val k))

end
end WeakUnits.Cells.DefinitionSeven
