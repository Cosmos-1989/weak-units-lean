module
public import WeakUnits.UnionValues

@[expose] public section

/-! # Restriction of function complexes into a Kan object -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

theorem Below.one (u : Below U V) (n) : Function.Injective (@u.embed.app n) :=
  fun {_ _} e => Subtype.ext (congrArg (fun t : V.toSimp.obj n => t.val) e)

theorem Below.vertical (u : Below U V) (w : Vertical.Anodyne (inside U V)) :
    Theta.VerticalTest u.embed := by
  apply Vertical.Anodyne.change w
  intro n t
  constructor
  · exact fun h => ⟨⟨t.val,h⟩,rfl⟩
  rintro ⟨a,rfl⟩
  exact a.property

namespace Functions
variable {f : Map X Y}

theorem inject {s t : PartialMap U (functions X Y)} (e : decode s = decode t) : s = t :=
  (encode_decode _).symm.trans ((congrArg encode e).trans (encode_decode _))

theorem lift (k : KanObject Z) (m : ∀ n, Function.Injective (@f.app n)) (u : Below U V)
    (h : Vertical.Anodyne (Boxes.union f.range u.embed.range).asPart) :
    Lifts (pre f Z) u := by
  intro a b e
  have d : Boxes.Pair f u.embed (decode b) (decode a) := fun x y =>
    congrArg (fun q => Map.app (decode q) (x,y)) e.symm
  let s := Boxes.glue m u.one d
  obtain ⟨l,w⟩ := Boxes.extend h k s.map
  refine ⟨encode l,inject ?_,inject ?_⟩
  · apply Map.ext
    intro n z
    refine Eq.trans (congrArg (fun q : Map (times Y V.toSimp) Z => q.app (m := n) (z.1,u.embed.app z.2)) (decode_encode l)) ?_
    exact (w (z.1,u.embed.app z.2) (.inr ⟨z.2,rfl⟩)).trans (s.south _ _)
  apply Map.ext
  intro n z
  refine Eq.trans (congrArg (fun q : Map (times Y V.toSimp) Z => q.app (m := n) (f.app z.1,z.2)) (decode_encode l)) ?_
  exact (w (f.app z.1,z.2) (.inl ⟨z.1,rfl⟩)).trans (s.west _ _)

theorem kan (k : KanObject Z) (m : ∀ n, Function.Injective (@f.app n)) :
    KanFibration (pre f Z) :=
  fun u w => lift k m u (Boxes.right _ (u.vertical w))

theorem trivial (k : KanObject Z) (m : ∀ n, Function.Injective (@f.app n))
    (h : Theta.VerticalTest f) : TrivialFibration (pre f Z) :=
  fun u => lift k m u (Boxes.left h _)

end Functions
end WeakUnits.Pasting
