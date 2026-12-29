module
public import Geometry.PositiveDiagrams
public import WeakUnits.BinaryShapeIntersection
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq

@[expose] public section

/-! # Bicartesian squares before and after restriction to positive maps -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Limits Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Positive
namespace Gluing
variable {C : Theta.Cat} {W : Wide C}

variable {A B D : Pos W} {l r : A ⟶ B} {p q : B ⟶ D}
open Joining

private theorem both {D : Type} [Category D] {x y z t : D}
    {a : x ⟶ y} {b : x ⟶ z} {c : y ⟶ t} {d : z ⟶ t}
    (u : IsPullback a b c d) (v : IsPushout a b c d) : BicartesianSq a b c d :=
  {u with isColimit' := v.isColimit'}

theorem ambient (u : Positive.Monic W) (h : Amalgam W l.val r.val p.val q.val)
    (k : Meets (C := C) l.val r.val p.val q.val) :
    BicartesianSq ((inclusion W).map l) ((inclusion W).map r)
      ((inclusion W).map p) ((inclusion W).map q) := by
  refine both ?_ ?_
  · apply IsPullback.mk' h.comm
    · intro T f g e _
      exact u l.property e
    intro T f g e
    exact k f g e
  · apply IsPushout.mk' h.comm
    · intro T f g e t
      exact h.ext f g e t
    intro T f g e
    obtain ⟨b,a,c,_⟩ := h.glued f g e
    exact ⟨b,a,c⟩

theorem positive (u : Positive.Monic W) (v : Hereditary W)
    (h : Amalgam W l.val r.val p.val q.val)
    (k : Meets (C := C) l.val r.val p.val q.val) :
    BicartesianSq l r p q := by
  refine both ?_ ?_
  · apply IsPullback.mk' (Subtype.ext h.comm)
    · intro T f g e _
      exact Subtype.ext (u l.property (congrArg Subtype.val e))
    intro T f g e
    obtain ⟨b,a,c⟩ := k f.val g.val (congrArg Subtype.val e)
    have m : W.has b := v l.property (a.symm ▸ f.property)
    exact ⟨⟨b,m⟩,Subtype.ext a,Subtype.ext c⟩
  · apply IsPushout.mk' (Subtype.ext h.comm)
    · intro T f g e t
      exact Subtype.ext (h.ext f.val g.val (congrArg Subtype.val e) (congrArg Subtype.val t))
    intro T f g e
    obtain ⟨b,a,c,m⟩ := h.glued f.val g.val (congrArg Subtype.val e)
    exact ⟨⟨b,m f.property g.property⟩,Subtype.ext a,Subtype.ext c⟩

end Gluing
end
end WeakUnits.Geometry.Sites
