module
public import WeakUnits.SelectedSquare

@[expose] public section

/-! # All three legs and the two simultaneous faces of a labelled product -/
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

open Twin (panel bothCols)
variable {R T : (theta n).Obj}
  (s : (M.inside.nerve (Ends x y)).obj R) (u : (M.inside.nerve (Ends y z)).obj R)
  (l : G.has s) (r : G.has u)

def atPair : (X.obj (panel R)).obj 0 := p.val _ (M.box_mem G h s u l r)

theorem readLeg (j : Side) :
    (X.act (leg R j)).app (M.atPair G h p s u l r) =
    p.val _ ((M.select G h).res (leg R j) (M.pairAt G s u l r)
      (positive_leg (site n) _ _) (M.box_mem G h s u l r)) :=
  (p.natural (leg R j) (positive_leg (site n) _ _) _ _).symm

theorem at₁ :
    (X.act (leg R .fst)).app (M.atPair G h p s u l r) = (M.down G h p).val _ l :=
  (M.readLeg G h p s u l r .fst).trans (p.congr (M.read₁ G s u l r))

theorem at₂ :
    (X.act (leg R .snd)).app (M.atPair G h p s u l r) = (M.down G h p).val _ r :=
  (M.readLeg G h p s u l r .snd).trans (p.congr (M.read₂ G s u l r))

theorem at₃ (hi : i.val = d) :
    (X.act (leg R .out)).app (M.atPair G h p s u l r) =
    (M.down G h p).val _ (G.mul (.top hi x y z) _ _ l r) :=
  (M.readLeg G h p s u l r .out).trans (p.congr (M.read₃ G s u l r hi))

variable {D : Disks.Pair n} (t : Couple G D (Ends x y)) (v : Couple G D (Ends y z))

theorem both_faces (j) :
    (X.act (bothCols (D.faces.face j))).app (M.atPair G h p t.cell v.cell t.top v.top) =
      M.atPair G h p t.base v.base t.bot v.bot := by
  have k : (site (n+1)).has (bothCols (D.faces.face j)) :=
    ⟨Increasing.ident _,fun _ _ _ => inert_mem n _ (D.faces.embedded j)⟩
  exact (p.natural _ k _ (M.box_mem G h t.cell v.cell t.top v.top)).symm.trans
    (p.congr (M.pair_res G _ _ _ _ _ _ _ _ _ (t.same j) (v.same j)))

end Mark
end
end Family
end WeakUnits.Cells
