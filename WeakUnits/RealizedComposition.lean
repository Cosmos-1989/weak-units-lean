module
public import WeakUnits.RealizedSpan
public import WeakUnits.HomDisplay
public import WeakUnits.CompositionSquare

@[expose] public section

/-! # Every hom composition in the display is computed by the complete composition span -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

namespace Mark
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    (h : d < 4) {L : Layer A.next} (N : Mark M.inside L)
    {X : Pre (theta (n+1))} (p : Values (M.select G h) X)
    (w : ∀ {a} (t : L.X a), G.has (a := a) (x := (theta n).pt) (N.val t))
    {x y z : A.X a}

open Disks (globes)
open Assembly (RealizedFamily BySpan)

variable {E : ∀ e, Marking (globes n) (G.diagrams e)}

def Products (hi : i.val = d) (s : RealizedFamily E (M.nextMap G h p)) :=
  ∀ a (x y z : A.X a),
    BySpan (Assembly.binary E _ s (Ends x y) (Ends y z)) (s.1 (Ends x z))
      (G.compose (.top hi x y z)) (M.proj G h p x y z) (M.result G h p x y z)

theorem products (hi : i.val = d) (s : RealizedFamily E (M.nextMap G h p))
    (b : M.Compatible G h p i hi) : M.Products G h p hi s := by
  intro a x y z
  obtain ⟨w,v,l,r⟩ := b a x y z
  exact Assembly.by_span _ _ w v l r

end Mark
end
end Family
end WeakUnits.Cells
