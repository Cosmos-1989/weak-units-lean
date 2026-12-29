module
public import WeakUnits.FaceSimplicialReplacement
public import WeakUnits.LimitLifting

@[expose] public section

/-! # Mapping coefficients on a diagram of faces -/
namespace WeakUnits.Theta.Support
open Site Ordinary Bar
open Pasting (Simp Map Arrow)
noncomputable section
namespace Boundary
variable {C : Cat} {S : Support C} {x y z : C.Obj}

variable (D : Cover S z) {n m : Nat} {p q : Face S z}

abbrev sections (p : Face S z) := (D.piece p.src).asPre

def along (f : (faces S z).Hom p q) : Site.NatMap (sections D p) (sections D q) where
  app a := ⟨_,forward D f a.property⟩
  natural g a := Subtype.ext (C.assoc g a.val f.val)

def coeff (T : Pre C) : Bar.Diagram (faces S z) where
  obj p := (sections D p).const.maps T
  res f := (along D f).const.into T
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

theorem from_pull (f : C.hom x y) (r : Bar.String (faces S z) n)
    (a : (sections D r.first).obj y) :
    (hocolim D |>.act f).app (fromString D r a) =
      fromString D r ((sections D r.first).res f a) := by
  refine ((diagram D x).recover (Bar.String.post (fromString D r a) (pull D f))).symm.trans ?_
  exact congrArg (fun v => fromString D r ((sections D r.first).res f v))
    ((diagram D y).first r a)

/-- The summand based at a chain of proper faces, with its full simplex parameter. -/
def chart (r : Bar.String (faces S z) n) :
    Transform ((sections D r.first).const.tensor (Pasting.simplex n)) (hocolim D) where
  val x := ⟨fun t => ((hocolim D).obj x).act t.2 (fromString D r t.1),
    fun u t => (((hocolim D).obj x).comp u t.2 _).symm⟩
  natural := by
    intro x y m f t
    exact (congrArg (((hocolim D).obj x).act t.2) (from_pull D f r t.1).symm).trans
      (((hocolim D).act f).natural _ _).symm

theorem chart_res (r : Bar.String (faces S z) n) (u : Arrow m n) :
    ((sections D r.first).const.vary (simplexMap u)).thenMap (chart D r) =
      ((along D (r.front u)).const.tensor _).thenMap (chart D (r.res u)) := by
  apply Transform.ext
  intro x k v
  exact congrArg (((hocolim D).obj x).act v.2) (operator D r v.1 u).symm

end Boundary
end
end WeakUnits.Theta.Support
