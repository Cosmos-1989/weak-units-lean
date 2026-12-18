module
public import WeakUnits.BinaryComposition
public import WeakUnits.HomLabelling
public import WeakUnits.MovingLabel

@[expose] public section

/-! # A natural lift of the pair of hom labels to the composition span -/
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

abbrev two (x y z : A.X a) :=
  (G.diagrams (Ends x y)).prod (G.diagrams (Ends y z))

abbrev span (x y z : A.X a) :=
  pairs X (M.tip G h p x) (M.tip G h p y) (M.tip G h p z)

abbrev proj (x y z : A.X a) :=
  project X (M.tip G h p x) (M.tip G h p y) (M.tip G h p z)

abbrev result (x y z : A.X a) :=
  Outer.Action.multiply X (M.tip G h p x) (M.tip G h p y) (M.tip G h p z)

def joint (s : (G.selection (Ends x y)).Grid R)
    (u : (G.selection (Ends y z)).Grid R) : ((M.span G h p x y z).obj R).obj 0 where
  entry := (M.partVertex G h p s.val s.property,M.partVertex G h p u.val u.property)
  shape := M.atPair G h p s.val u.val s.property u.property
  left := M.at₁ G h p _ _ _ _
  right := M.at₂ G h p _ _ _ _

theorem joint_natural (v : (theta n).hom T R) (k : (site n).has v)
    (s : (G.selection (Ends x y)).Grid R) (u : (G.selection (Ends y z)).Grid R) :
    M.joint G h p ((G.selection (Ends x y)).along v k s)
      ((G.selection (Ends y z)).along v k u) =
      ((M.span G h p x y z).act v).app (M.joint G h p s u) := by
  have e : (site (n+1)).has (bothCols v) := ⟨Increasing.ident _,fun _ _ _ => k⟩
  refine Witness.ext (Prod.ext (Subtype.ext ((M.down G h p).natural v k s.val s.property))
    (Subtype.ext ((M.down G h p).natural v k u.val u.property))) ?_
  exact ((p.natural _ e _ (M.box_mem G h s.val u.val s.property u.property)).symm.trans
    (p.congr (M.pair_res G _ _ _ _ v _ _ _ _ rfl rfl))).symm

def liftPairs (x y z : A.X a) :
    Mor (M.two G x y z) (restrict (site n) (M.span G h p x y z)) where
  val R := ⟨fun s => ((M.span G h p x y z).obj R).constant (M.joint G h p s.1 s.2) _,
    fun u _ => (((M.span G h p x y z).obj R).constant_natural _ u).symm⟩
  natural := by
    intro T R m f v s
    exact (congrArg (fun t => ((M.span G h p x y z).obj T).constant t m)
      (M.joint_natural G h p f v s.1 s.2)).trans
        (((M.span G h p x y z).act f).natural (Pasting.Arrow.drop m) _).symm

end Mark
end
end Family
end WeakUnits.Cells
