module
public import WeakUnits.AnchoredPathsIso
public import WeakUnits.OverEquivalence
public import WeakUnits.RelativeEdgeClasses

@[expose] public section

/-! # A relative Kan fibration induces a Kan fibration of strict fibres -/
namespace WeakUnits.Pasting.Over
open Arc (fibre atEnd)
open PathObject Fillers Fillers.Moving
open Theta.Indexed (Extensions)
variable {X Y A B Z : Simp} {m n : Nat}
variable {f : Map X Y} {g : Map A B} (a : Map X A) (b : Map Y B)
  (h : ∀ {n} (x : X.obj n), b.app (f.app x) = g.app (a.app x))
  {x : A.obj 0} {y : B.obj 0} (w : g.app x = y)

theorem corner_kan (r : KanFibration (Fork.pair (f := b) (g := g) f a h)) :
    KanFibration (map a b h w) := by
  intro K U V j d p q e
  let bottom : PartialMap V (Fork.obj b g) :=
    { val := fun t l => ⟨(q.val t l).val,A.constant x _,
        (q.val t l).property.trans (const_eq w _).symm⟩
      natural := fun u t l => Fork.Pair.ext
        (congrArg Subtype.val (q.natural u t l)) (A.constant_natural x u).symm }
  obtain ⟨t,d,v⟩ := r j d (p.post (fibre a x).incl) bottom
    (PartialMap.ext fun u l => Fork.Pair.ext (congrArg Subtype.val (val_eq e u l))
      (p.val u l).property)
  exact ⟨⟨fun u l => ⟨t.val u l,congrArg Fork.Pair.snd (val_eq v u l)⟩,
    fun u z l => Subtype.ext (t.natural u z l)⟩,
    PartialMap.ext fun u l => Subtype.ext (val_eq d u l),
    PartialMap.ext fun u l => Subtype.ext (congrArg Fork.Pair.fst (val_eq v u l))⟩

end WeakUnits.Pasting.Over
