module
public import WeakUnits.FibreRelations
public import WeakUnits.PathComparison

@[expose] public section

/-! # Fibre maps of relatively trivial fibrations -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Over
open Arc (fibre)
variable {f : Map X Y} {g : Map A B} (a : Map X A) (b : Map Y B)
  (h : ∀ {n} (x : X.obj n), b.app (f.app x) = g.app (a.app x))
  {x : A.obj 0} {y : B.obj 0} (w : g.app x = y)

include w in
theorem const_eq (m : Nat) :
    g.app (A.constant x m) = B.constant y m :=
  (g.natural _ x).trans (congrArg (fun z => B.constant z m) w)

def map : Map (fibre a x).toSimp (fibre b y).toSimp where
  app t := ⟨f.app t.val,(h t.val).trans
    ((congrArg g.app t.property).trans (const_eq w _))⟩
  natural u t := Subtype.ext (f.natural u t.val)

theorem trivial (r : TrivialFibration (Fork.pair (f := b) (g := g) f a h)) :
    TrivialFibration (map a b h w) := by
  intro K U V j p q e
  let bottom : PartialMap V (Fork.obj b g) :=
    { val := fun t l => ⟨(q.val t l).val,A.constant x _,
        (q.val t l).property.trans (const_eq w _).symm⟩
      natural := fun u t l => Fork.Pair.ext
        (congrArg Subtype.val (q.natural u t l)) (A.constant_natural x u).symm }
  obtain ⟨t,d,v⟩ := r j (p.post (fibre a x).incl) bottom
    (PartialMap.ext fun u l => Fork.Pair.ext (congrArg Subtype.val (val_eq e u l))
      (p.val u l).property)
  exact ⟨⟨fun u l => ⟨t.val u l,congrArg Fork.Pair.snd (val_eq v u l)⟩,
    fun u z l => Subtype.ext (t.natural u z l)⟩,
    PartialMap.ext fun u l => Subtype.ext (val_eq d u l),
    PartialMap.ext fun u l => Subtype.ext (congrArg Fork.Pair.fst (val_eq v u l))⟩

theorem kan (k : KanFibration a) (x : A.obj 0) : KanObject (fibre a x).toSimp := by
  intro K U V j v p
  let z : PartialMap V A := ⟨fun _ _ => A.constant x _,fun u _ _ => (A.constant_natural x u).symm⟩
  obtain ⟨t,d,r⟩ := k j v (p.post (fibre a x).incl) z
    (PartialMap.ext fun u l => (p.val u l).property)
  exact ⟨⟨fun u l => ⟨t.val u l,val_eq r u l⟩,fun u z l => Subtype.ext (t.natural u z l)⟩,
    PartialMap.ext fun u l => Subtype.ext (val_eq d u l)⟩

end Over
end WeakUnits.Pasting
