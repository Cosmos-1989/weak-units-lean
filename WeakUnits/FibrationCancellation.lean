module
public import WeakUnits.MapsOnFibres
public import WeakUnits.SaturationEquivalence

@[expose] public section

/-! # Removing a monic target inclusion from a Kan lifting problem -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

theorem KanFibration.remove {p : Map X Y} (q : Map Y Z)
    (e : ∀ n, Function.Injective (@q.app n)) (k : KanFibration (p.thenMap q)) : KanFibration p := by
  intro K U V i a f g l
  obtain ⟨t,b,c⟩ := k i a f (g.post q) (congrArg (fun r => PartialMap.post r q) l)
  exact ⟨t,b,PartialMap.ext fun y h => e _ (val_eq c y h)⟩

theorem Over.fibration {p : Map X A} {q : Map Y A} (f : Map X Y)
    (w : ∀ {m} (t : X.obj m), q.app (f.app t) = p.app t) (k : KanFibration f) (a : A.obj 0) :
    KanFibration (Over.map p q (f := f) (g := identity A) w (x := a) rfl) := by
  intro K U V i b s r l
  obtain ⟨t,u,v⟩ := k i b (s.post (Arc.fibre p a).incl) (r.post (Arc.fibre q a).incl)
    (PartialMap.ext fun z h => congrArg Subtype.val (val_eq l z h))
  exact ⟨⟨fun z h => ⟨t.val z h,(w _).symm.trans
    ((congrArg q.app (val_eq v z h)).trans (r.val z h).property)⟩,
    fun d z h => Subtype.ext (t.natural d z h)⟩,
    PartialMap.ext fun z h => Subtype.ext (val_eq u z h),
    PartialMap.ext fun z h => Subtype.ext (val_eq v z h)⟩
end WeakUnits.Pasting
