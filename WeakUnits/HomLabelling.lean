module
public import WeakUnits.SelectedSquare
public import WeakUnits.CompleteHoms
public import WeakUnits.RectangularNerve
public import WeakUnits.BinarySpaces

@[expose] public section

/-! # Labels on a whole hom nerve land in the corresponding hom presheaf -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

namespace Grids
variable {F : Family S n} (G : Grids F)

abbrev diagrams (a : B) := (G.selection a).discrete

def compose (k : S.P i a b c) : Mor ((G.diagrams a).prod (G.diagrams b)) (G.diagrams c) where
  val _ := ⟨fun t => ⟨F.act k t.1.val t.2.val,G.mul k _ _ t.1.property t.2.property⟩,
    fun _ _ => rfl⟩
  natural f _ _ := Subtype.ext (F.natural f k _ _).symm

end Grids

def Values.map {F : Family S n} {G : Grids F} {X : Pre (theta n)}
    (p : Values G X) (a : B) : Mor (G.diagrams a) (restrict (site n) X) where
  val x := ⟨fun t => (X.obj x).constant (p.val t.val t.property) _,
    fun u _ => ((X.obj x).constant_natural _ u).symm⟩
  natural := by
    intro x y m f v t
    exact (congrArg (fun z => (X.obj x).constant z m) (p.natural f v t.val t.property)).trans
      ((X.act f).natural (Pasting.Arrow.drop m) _).symm

namespace Mark
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    (h : d < 4) {L : Layer A.next} (N : Mark M.inside L)
    {X : Pre (theta (n+1))} (p : Values (M.select G h) X)
    (w : ∀ {a} (t : L.X a), G.has (a := a) (x := (theta n).pt) (N.val t))
    {x y z : A.X a}

open Outer.Action
variable {R T : (theta n).Obj}
  (s : (M.inside.nerve (Ends x y)).obj R) (l : G.has s)

def partVertex : ((hom X (M.tip G h p x) (M.tip G h p y)).obj R).obj 0 :=
  ⟨(M.down G h p).val s l,
    (p.natural (a := a) (Strings.source R) (vertex_mem (site n) _ _) s.val
      (M.suspend G h (p := x) (q := y) _ l)).symm.trans
      ((p.congr s.property.1).trans ((Outer.ob X).constant_zero _).symm),
    (p.natural (a := a) (Strings.target R) (vertex_mem (site n) _ _) s.val
      (M.suspend G h (p := x) (q := y) _ l)).symm.trans
      ((p.congr s.property.2).trans ((Outer.ob X).constant_zero _).symm)⟩

abbrev target (x y : A.X a) := hom X (M.tip G h p x) (M.tip G h p y)

def homLabel (x y : A.X a) :
    Mor (G.diagrams (Ends x y)) (restrict (site n) (M.target G h p x y)) where
  val R := ⟨fun t => ((M.target G h p x y).obj R).constant (M.partVertex G h p t.val t.property) _,
    fun u _ => (((M.target G h p x y).obj R).constant_natural _ u).symm⟩
  natural f v t := Subtype.ext (((M.down G h p).map (Ends x y)).natural f v t)

end Mark
end
end Family
end WeakUnits.Cells
