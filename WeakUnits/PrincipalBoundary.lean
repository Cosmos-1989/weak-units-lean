module
public import WeakUnits.CoherentSolutions
public import WeakUnits.FillerFibrations

@[expose] public section

/-! # Enlarging each proper part by the principal globe, with arbitrary parameters -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

namespace Stage
open Problem (read read_old read_given read_nat)
variable {S : Stage B} {d : Problem B T U}

open Pasting.Fillers (attach)

noncomputable def expanded (i : S.punctured.Obj) (q : Map L (S.target d)) :
    PartialMap (Pasting.full (times L K)) (space (cut S.domain i.label) T) where
  val t _ :=
    { val := fun _ h => (lower (q.app t.1) t.2).val _ h
      natural := fun f g h => ((lower (q.app t.1) t.2).congr _ (S.domain.stable f h)
        (P.comp f g i.label).symm).trans ((lower (q.app t.1) t.2).natural f _ h) }
  natural u t _ := Label.ext fun _ h => Label.at_eq
    ((congrArg (fun a => lower a (K.act u t.2)) (q.natural u t.1)).trans
      (lower_nat _ t.2 u)) _ h

theorem expanded_compatible (i : S.punctured.Obj) (a : (d.atSection i.label).obj n)
    (b : (S.target d).obj n) (t : K.obj n) (e : ((S.based d).proj i).app a = b)
    (f : C.hom x i.src) (h : S.domain.has (P.res f i.label)) :
    (T.act f).app (read a t (Arrow.ident _)) = (lower b t).val _ h := by
  by_cases l : B.has (P.res f i.label)
  · exact (read_old _ _ _ _ l).trans (lower_old _ _ _ l).symm
  obtain ⟨g,w⟩ := h.resolve_left l
  have p := factor (S := S) (i := i) f g l w
  have c : (T.act (S.leg i)).app (read a t (Arrow.ident _)) = read b t (Arrow.ident _) :=
    congrArg (fun z => read z t (Arrow.ident _)) e
  refine Eq.trans (congrArg (fun j => (T.act j).app (read a t (Arrow.ident _))) p) ?_
  exact (T.comp _ _ _).symm.trans ((congrArg (T.act g).app (c.trans (lower_base b t).symm)).trans
    (((lower b t).natural g _ (occurs _ _)).symm.trans ((lower b t).congr _ h w)))

theorem expanded_square (i : S.punctured.Obj) (q : Map L (S.target d))
    (a : PartialMap W (d.atSection i.label))
    (e : ∀ {n} (t : L.obj n) k, ((S.based d).proj i).app (a.val t k) = q.app t) :
    (attach a).post (Site.evaluate T (cut S.domain i.label)) =
      (expanded i q).restr (Pasting.Fillers.inc _) := by
  apply PartialMap.ext
  rintro n ⟨t,u⟩ (v|v)
  · apply Label.ext
    intro x f h
    exact (congrArg (T.act f).app ((Pasting.Fillers.outer a).first _
      (Pasting.Fillers.agree a) (t,u) v)).trans (expanded_compatible i _ _ u (e t v) f h)
  apply Label.ext
  intro x f h
  exact (congrArg (T.act f).app ((Pasting.Fillers.outer a).second _
    (Pasting.Fillers.agree a) (t,u) v)).trans
    (((d.given.val u v).natural f i.label trivial).symm.trans
      (Label.at_eq (lower_given (q.app t) u v) _ h).symm)

end Stage

end WeakUnits.Theta.Attachment
