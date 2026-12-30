module
public import WeakUnits.PartitionedDiagrams

@[expose] public section

/-! # Hom diagrams of a summand are full simplicial fibres -/
namespace WeakUnits.Theta.Positive.Decomposes
open Site Strings Collapse.Wreath
open Outer (ob)
open Outer.Action (hom atPair)
open Outer.DK (sends points onHomAt)
noncomputable section
variable {I B : Type} {C : Cat} {E : I → Pre (wreath C)} {Y : B → Pre (wreath C)}
    {f : I → B} {g : ∀ i, Transform (E i) (Y (f i))} (p : Decomposes f g)
    {i : I} {a b : (ob (E i)).obj 0} {c d : (ob (Y (f i))).obj 0}
    (l : sends (g i) a = c) (r : sends (g i) b = d)
theorem constant (l : sends (g i) a = c) (m : Nat) :
    (points (g i)).app ((ob (E i)).constant a m) = (ob (Y (f i))).constant c m :=
  ((points (g i)).natural (Pasting.Arrow.drop m) a).trans
    (congrArg (fun t => (ob (Y (f i))).constant t m) l)

include p

theorem hom_injective (t : C.Obj) (m : Nat) :
    Function.Injective (((onHomAt (g i) l r).val t).app (m := m)) :=
  fun _ _ e => Subtype.ext ((p (susp t)).mono i m (congrArg Subtype.val e))

theorem hom_onto (t : C.Obj) (m : Nat) :
    Function.Surjective (((onHomAt (g i) l r).val t).app (m := m)) := by
  intro x
  obtain ⟨y,h⟩ := p.recover i (Strings.source t) x.val ((ob (E i)).constant a m)
    (x.property.1.trans (constant l m).symm)
  have w : (atPair (E i) a b t).has y := by
    constructor
    · apply (p (wreath C).pt).mono i m
      exact ((g i).natural (Strings.source t) y).trans
        ((congrArg ((Y (f i)).act (Strings.source t)).app h).trans
          (x.property.1.trans (constant l m).symm))
    · apply (p (wreath C).pt).mono i m
      exact ((g i).natural (Strings.target t) y).trans
        ((congrArg ((Y (f i)).act (Strings.target t)).app h).trans
          (x.property.2.trans (constant r m).symm))
  exact ⟨⟨y,w⟩,Subtype.ext h⟩

end
end WeakUnits.Theta.Positive.Decomposes
