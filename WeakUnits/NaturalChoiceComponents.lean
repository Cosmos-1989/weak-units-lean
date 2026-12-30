module
public import WeakUnits.CoherentChoiceSpace

@[expose] public section

/-! # The projection from the space of factorizations detects the required component -/
namespace WeakUnits.Theta.Positive.RealizedProduct
open Pasting (Arrow HEquiv Homotopic)
open Pasting.Translation (hold evaluate flip cancel)
open Pasting.Coordinates (joint)
open Rect.Direct (component)
noncomputable section
variable {C : Cat} {X Y Z W : Pre C} {p : Transform W X} {q : Transform W Y}
open Pasting (Map Simp)
open Pasting.PathObject (path ev)
open Pasting.MappingPath (last)
open Pasting.Fillers (Acyclic acyclic_fibre)

variable (u : Transform W X) (r : Transform W Z)

theorem ends {K : Simp} (s : (path K).obj 0) :
    K.cls ((ev K 0).app s) = K.cls ((ev K 1).app s) := by
  let t : K.obj 1 := s.app (Arrow.ident 1,Arrow.drop 1)
  have e (i : Fin 2) : (ev K i).app s = Pasting.Arc.atEnd t i := by
    have h := s.natural (Pasting.Cylinder.const i 0) (Arrow.ident 1,Arrow.drop 1)
    have z : Arrow.ident 0 = Arrow.drop 0 :=
      Arrow.ext fun _ h => Nat.eq_zero_of_le_zero h
    exact (congrArg (fun a => s.app (Pasting.Cylinder.const i 0,a)) z).trans h
  rw [e,e]
  exact Pasting.Arc.same t

theorem realizes (z : (choices u r).obj 0) :
    (W.maps Z).cls (u.thenMap (underlying z)).plain = (W.maps Z).cls r.plain := by
  have e := ends z.val.line
  have l := z.val.eq
  have h : (ev (W.maps Z) 1).app z.val.line = r.plain :=
    z.property.trans ((W.maps Z).constant_zero _)
  rw [← l,h] at e
  unfold underlying
  rw [show (u.thenMap (Transform.forget z.val.source)).plain =
    (u.into Z).app (Transform.forget z.val.source).plain from rfl,Transform.plain_forget]
  exact e

theorem comparison (h : ∀ i, HEquiv (u.val i)) (k : InjectiveFibrant Z)
    {b c : Transform X Z} (e : (W.maps Z).cls (u.thenMap b).plain = (W.maps Z).cls r.plain)
    (d : (W.maps Z).cls (u.thenMap c).plain = (W.maps Z).cls r.plain) :
    (X.maps Z).cls b.plain = (X.maps Z).cls c.plain :=
  (Entire.into_equiv h k).one (e.trans d.symm)

end
end WeakUnits.Theta.Positive.RealizedProduct
