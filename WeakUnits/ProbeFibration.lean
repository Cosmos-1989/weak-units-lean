module
public import WeakUnits.PositiveYoneda

@[expose] public section

/-! # Restriction along a disjoint family of monic positive probes is a Kan fibration -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Probes
open Pasting (SimpIso)
open Pasting.Families (pi)
variable {I : Type} {D : I → C.Obj}

variable (f : ∀ i, C.hom (D i) x) (h : ∀ i, W.has (f i))

def maps : Mor (family W D) (family W (fun _ : Unit => x)) where
  val _ := ⟨fun t => ⟨(),_,W.comp t.2.property (h t.1)⟩,fun _ _ => rfl⟩
  natural a _ t := Sigma.ext rfl (heq_of_eq (Subtype.ext (C.assoc a t.2.val (f t.1))))

def Disjoint : Prop := ∀ y, Function.Injective (fun u : Entry W D y => C.mul u.2.val (f u.1))

theorem monic (e : Disjoint (W := W) f) : (maps f h).Monic :=
  fun y _ _ _ w => e y (congrArg (fun u : Entry W (fun _ : Unit => x) y => u.2.val) w)

def restrictAll (P : Space W) (f : ∀ i, C.hom (D i) x) (h : ∀ i, W.has (f i)) :
    Map (P.obj x) (pi (fun i => P.obj (D i))) :=
  ⟨fun t i => (P.act (f i) (h i)).app t,fun u t => funext fun i => (P.act _ (h i)).natural u t⟩

theorem action_eq (P : Space W) {f g : C.hom y x} (h : W.has f) (k : W.has g) (e : f = g)
    (t : (P.obj x).obj n) : (P.act f h).app t = (P.act g k).app t := by
  subst g
  rfl

theorem fibration (k : Fibrant P) (e : Disjoint (W := W) f) :
    KanFibration (restrictAll P f h) := by
  have v : ((single x P).inv.thenMap ((maps f h).into P)).thenMap (yoneda D P).to =
      restrictAll P f h := by
    apply Map.ext
    intro n t
    exact funext fun i => (congrArg (P.act _ (W.comp (W.unit _) (h i))).app
      ((P.obj x).ident t)).trans (action_eq P _ _ (C.left _) t)
  rw [← v]
  intro Z U V i w
  exact Bar.Diagram.NatMap.kan_seq
    (Bar.Diagram.NatMap.kan_seq (TrivialFibration.kan (single x P).symm.trivial)
      (k.maps_kan (monic f h e))) (TrivialFibration.kan (yoneda D P).trivial) i w

theorem one (k : Fibrant P) (a : C.hom y x) (l : W.has a)
    (d : ∀ {z} (u v : C.hom z y), C.mul u a = C.mul v a → u = v) : KanFibration (P.act a l) := by
  let b : Unit → C.Obj := fun _ => y
  have e : Disjoint (W := W) (D := b) (fun _ => a) := by
    rintro z ⟨⟨⟩,s,h⟩ ⟨⟨⟩,t,m⟩ w
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (d s t w)))
  let j : SimpIso (pi (fun _ : Unit => P.obj y)) (P.obj y) :=
    ⟨Pasting.Families.atCoord _ (),⟨fun t _ => t,fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩
  intro Z U V i w
  exact Bar.Diagram.NatMap.kan_seq (fibration _ (fun _ => l) k e)
    (TrivialFibration.kan j.trivial) i w

end Probes
end Positive
end WeakUnits.Theta
