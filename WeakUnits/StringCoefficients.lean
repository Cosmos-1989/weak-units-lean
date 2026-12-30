module
public import WeakUnits.PresentationAmalgamation
public import WeakUnits.FaceCoherentCones

@[expose] public section

/-! # The diagram of old parts and the simplices indexing its homotopy colimit -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Replacements
variable (B : Part P) {i j : (index D).Obj}

abbrev pieces (i : (index D).Obj) := (cut B i.label).asPre

def along (f : (index D).Hom i j) : Site.NatMap (pieces B i) (pieces B j) where
  app a := ⟨C.mul a.val f.val,(congrArg B.has
    ((P.comp _ _ _).symm.trans (congrArg (P.res a.val) f.property))).mpr a.property⟩
  natural g a := Subtype.ext (C.assoc g a.val f.val)

def coeff (D : Part P) (T : Pre C) : Bar.Diagram (index D) where
  obj p := (pieces B p).const.maps T
  res f := (along B f).const.into T
  unit := by
    intro p n a
    apply Transform.ext
    intro x m v
    exact congrArg (fun t => (a.val x).app (t,v.2)) (Subtype.ext (C.right v.1.val))
  comp := by
    intro p q r n f g a
    apply Transform.ext
    intro x m v
    exact congrArg (fun t => (a.val x).app (t,v.2))
      (Subtype.ext (C.assoc v.1.val f.val g.val))

def fromString (p : Bar.String (index D) n) (a : (pieces B p.first).obj x) :
    OuterFrame B D x n := ⟨⟨p,a.val⟩,a.property⟩

def chart (p : Bar.String (index D) n) :
    Transform ((pieces B p.first).const.tensor (Pasting.simplex n)) (boundaryBar B D) where
  val x := ⟨fun t => ((boundaryBar B D).obj x).act t.2 (fromString B p t.1),
    fun u t => (((boundaryBar B D).obj x).comp u t.2 _).symm⟩
  natural f t := ((boundaryBar B D).act f |>.natural t.2 (fromString B p t.1)).symm

theorem chart_res (p : Bar.String (index D) n) (u : Arrow m n) :
    ((pieces B p.first).const.vary (simplexMap u)).thenMap (chart B p) =
      ((along B (p.front u)).const.tensor _).thenMap (chart B (p.res u)) := by
  apply Transform.ext
  intro x k v
  exact (((boundaryBar B D).obj x).comp v.2 u (fromString B p v.1)).symm

end Replacements

end WeakUnits.Theta.Attachment
