module
public import WeakUnits.PureNativeNerve

@[expose] public section

/-! # From a presentation of a fixed composite to a compatible predicate -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

open Theta.Positive.PureSite
namespace Diagram

abbrev pureNerve (N : System initial.{0} (site n)) := nerve N PUnit.unit
variable {N : System initial.{0} (site n)} {p : PureSite.Term.Cell (pureNerve N)}

abbrev present {P : Profile n} (k : P.large)
    (x : (N.atShape P.shape).X PUnit.unit) (w : total N P x = p) :
    PureSite.Term.Presentation p where
  src := some ⟨P.shape,P.pure⟩
  high := (tall_iff n _).mp P.tall
  nonglobe := k
  label := x
  value := w

theorem exists_presentation {r : Arity (headLayer N)} (v : Decomposes N r)
    (w : 1 < weight N PUnit.unit r p) : Nonempty (PureSite.Term.Presentation p) := by
  rcases v (a := PUnit.unit) p w with ⟨_,_,_,h,_⟩|⟨P,k,x,e⟩
  · cases h
  exact ⟨present k x e⟩

abbrev Invariant (H : PureSite.Term.Presentation p → Prop) :=
  ∀ {i j}, (PureSite.Term.presentations p).Hom i j → (H i ↔ H j)

variable {H : PureSite.Term.Presentation p → Prop}

def test (H : PureSite.Term.Presentation p → Prop) (P : Profile n) (k : P.large)
    {a : PUnit} (x : (N.atShape P.shape).X a) :=
  ∀ e : total N P x = p, H (present k x e)

theorem preserved (v : Invariant H) {P Q : Profile n} (u : P.large) (w : Q.large)
    (f : (theta n).hom P.shape Q.shape) (s : (site n).has f)
    (t : (Support.thetaSystem n).active f) {a : PUnit} (x : (N.atShape Q.shape).X a) :
    test H P u ((N.pull f s).val _ x) ↔ test H Q w x := by
  have e := total_active (N := N) (P := P) (Q := Q) f s t x
  constructor
  · intro l k
    exact (v (i := present u _ (e.trans k)) (j := present w x k)
      ⟨⟨f,s⟩,t,rfl⟩).mp (l _)
  · intro l k
    exact (v (i := present u _ k) (j := present w x (e.symm.trans k))
      ⟨⟨f,s⟩,t,rfl⟩).mpr (l _)

def marking (v : Invariant H) : Marked N where
  root := ⟨fun k => False.elim k,fun k => False.elim k,fun _ k => False.elim k⟩
  holds := test H
  refine := preserved v
  lower {_} _ {_ _ _ _} k := False.elim k

end Diagram

end Native
end
end WeakUnits.Cells
