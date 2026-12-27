module
public import WeakUnits.MovingSeed

@[expose] public section

/-! # Substitution before comparison in the same indexing functor -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

open PureSite Thicken
variable {J L : Cat} {W : Wide J} {Z : Wide L} {F G : Theta.Fun J L} {f : FaceMap S T}
    {A' : Layer T} {X Y : Shape J} {x y : J.Obj}

namespace Moving

def After {N N' : System S W} {M : System T Z}
    (u : Native.Map (FaceMap.ident _) N N') (l : Moving F f N' M) (r : Moving F f N M) :=
  ∀ x a (v : (N.atShape x).X a),
    (r.atShape x).val a v = (l.atShape x).val a ((u.atShape x).val a v)

variable {N N' : System A.next W} {M : System A'.next Z}
    {p : Step f A A'} {u : Native.Map (FaceMap.ident _) N N'}
    {l : Moving F p.next N' M} {r : Moving F p.next N M}

theorem After.step (b : After u l r) (h : d < 4) :
    After (String.extendMap (p := Step.ident A) u h) (l.step h) (r.step h) := by
  intro X a v
  exact String.ext (fun _ _ => rfl) (fun j => heq_of_eq (b _ _ (String.cell v j)))

open Diagram
variable {P P' : System initial.{0} (site n)} {Q : System initial.{0} (site (n+1))}
    {R : Pre (siteCat (n+1))}
    {a : Moving (Reduction.top n).i (FaceMap.ident _) P' Q}
    {b : Moving (Reduction.top n).i (FaceMap.ident _) P Q}
    {g : Native.Map (FaceMap.ident _) P P'}

theorem After.onBase (e : After g a b) (z : NatMap (pureNerve Q) (R.level 0))
    {x} (t : (pureNerve P).obj x) :
    (Moving.onBase z b).app t = (Moving.onBase z a).app ((Plane.Transfer.nerve g).app t) := by
  cases x with
  | none => cases t
  | some x =>
    exact congrArg (@z.app (some ((Lower.included n).obj x))) (e x.val _ t)

end Moving

end Native
end
end WeakUnits.Cells
