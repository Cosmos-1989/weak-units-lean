module
public import WeakUnits.NativeRestriction
public import WeakUnits.ChosenGridMap

@[expose] public section

/-! # The image comparison commutes with every compatible ambient map -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native
variable {N : System S (site n)} {F : Family S n} {G : Grids F}

namespace Image
def Square {E : Family T n} {D : System T (site n)} {H : Grids E}
    (u : Image N G) (v : Image D H) (m : Family.Morphism f F E) (g : Map f N D) : Prop :=
  ∀ {a x} (r : (N.atShape x).X a), (m.app a).app (u.out r) = v.out ((g.atShape x).val a r)

theorem bottom {F : Family S 0} {E : Family T 0} (m : Family.Morphism f F E) :
    Square (ground F) (ground E) m (constMap m.vertex (site 0)) := fun _ => rfl

variable {F : Family S (n+1)} {E : Family T (n+1)} {A : Layer S} {A' : Layer T}
    {N : System A.next (site n)} {D : System A'.next (site n)}
    {M : Mark F A} {L : Mark E A'} {G : Grids M.inside} {H : Grids L.inside}
    {u : Image N G} {v : Image D H} {p : Step f A A'} {g : Map p.next N D}

theorem up (m : Family.Morphism f F E) (e : ∀ a t, (m.app a).app (M.val t) = L.val (p.val a t))
    (w : Square u v (m.higher M.embedding L.embedding p e) g) (h : d < 4) :
    Square (u.step h) (v.step h) m (String.extendMap g h) := by
  intro a x r
  change (m.app a).app (u.join r) = v.join (String.map g r)
  apply (E.spine_at _).one
  apply Strip.ext
  · intro j b
    exact ((m.app a).natural _ _).symm.trans ((congrArg (m.app a).app (u.vertex r j b)).trans
      ((e _ _).trans (v.vertex (String.map g r) j b).symm))
  intro j
  exact ((m.app a).natural _ _).symm.trans ((congrArg (m.app a).app (u.column r j)).trans
    ((congrArg Subtype.val (w (r.cell j))).trans (v.column (String.map g r) j).symm))
end Image

end Native
end
end WeakUnits.Cells
