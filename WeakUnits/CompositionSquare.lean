module
public import WeakUnits.LabelledPairs

@[expose] public section

/-! # Composition commutes with each labelled hom comparison via a single natural witness -/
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

open Outer.Action
open Twin (bothCols panel)
variable {R T : (theta n).Obj}

theorem input_square (x y z : A.X a) :
    (M.liftPairs G h p x y z).seq (arrow (site n) (M.proj G h p x y z)) =
    (M.homLabel G h p x y).prod (M.homLabel G h p y z) := rfl

theorem output_square (hi : i.val = d) (x y z : A.X a) :
    (M.liftPairs G h p x y z).seq (arrow (site n) (M.result G h p x y z)) =
    (G.compose (.top hi x y z)).seq (M.homLabel G h p x z) := by
  apply Mor.ext
  intro t m s
  apply Subtype.ext
  have l := M.at₃ G h p s.1.val s.2.val s.1.property s.2.property hi
  exact ((X.act (leg t .out)).natural (Pasting.Arrow.drop m) _).trans
    (congrArg (fun b => (X.obj (susp t)).constant b m) l)

def Compatible (i : Fin 4) (hi : i.val = d) :=
  ∀ a (x y z : A.X a), Outer.Action.Equiv (M.proj G h p x y z) ∧
    ∃ v : Mor (M.two G x y z) (restrict (site n) (M.span G h p x y z)),
      v.seq (arrow (site n) (M.proj G h p x y z)) =
        (M.homLabel G h p x y).prod (M.homLabel G h p y z) ∧
      v.seq (arrow (site n) (M.result G h p x y z)) =
        (G.compose (.top hi x y z)).seq (M.homLabel G h p x z)

theorem compatible_maps {Z : Pasting.Simp} {E : Boundary (restrict (site (n+1)) X) Z}
    (g : E.Good (Support.thetaSystem (n+1))) (hi : i.val = d) :
    M.Compatible G h p i hi :=
  fun _ x y z => ⟨project_equiv _ _ _ _ g,_,M.input_square G h p x y z,
    M.output_square G h p hi x y z⟩

end Mark
end
end Family
end WeakUnits.Cells
