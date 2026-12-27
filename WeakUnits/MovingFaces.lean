module
public import WeakUnits.MovingSystems

@[expose] public section

/-! # Compatibility of diagram maps with substitution and fixed faces -/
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
open Native.String

/-- Restricting a label along a natural family of faces agrees with
    first substituting in the source and then applying the lower map. -/
def Square {N N' : System S W} {M : System T Z}
    (e : Direction F G) (u : Native.Map (FaceMap.ident _) N N')
    (l : Moving F f N' M) (r : Moving G f N M) :=
  ∀ x (t : Z.has (e.val x)) a (v : (N.atShape x).X a),
    (M.pull _ t).val _ ((r.atShape x).val a v) =
      (l.atShape x).val a ((u.atShape x).val a v)

variable {N N' : System A.next W} {M : System A'.next Z}
    {p : Step f A A'} {e : Direction F G}
    {u : Native.Map (FaceMap.ident _) N N'}
    {l : Moving F p.next N' M} {r : Moving G p.next N M}

theorem Square.step (b : Square e u l r) (h : d < 4) :
    Square e.slots (Native.String.extendMap (p := Step.ident A) u h) (l.step h) (r.step h) := by
  intro X t a v
  refine String.ext (fun _ _ => rfl) ?_
  intro j
  apply heq_of_eq
  let w := row r (a := a) (X := X) v
  let m := picked (e.lifted X) t j
  exact (w.singleton h (l := j.val) j.isLt m).trans
    (b (Shape.slot X j) (t.2 j j (self j)) _ (String.cell v j))

end Moving

end Native
end
end WeakUnits.Cells
