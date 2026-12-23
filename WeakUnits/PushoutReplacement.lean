module
public import WeakUnits.PushoutMapping
public import WeakUnits.RowFactorization
public import WeakUnits.EquivalenceSpan

@[expose] public section

/-! # Functorial injective replacement of a pushout -/

namespace WeakUnits.Theta
open Site
open Pasting (Arrow Simp Map simplex HEquiv KanObject TrivialFibration)
variable {C : Cat} {X Y Z T R : Pre C} {K : Simp}
namespace SmallObject
noncomputable section
variable {a : Transform X Y} {b : Transform X Z} {c : Transform Y T} {d : Transform Z T}

namespace Replacement
open Positive.Row (replace replace_equiv replace_fibrant replace_mono replace_vertical at_entry)

def tests (C : Cat) : Empty → Test C := Empty.elim

abbrev model (X : Pre C) := Positive.Entire.Fill.obj (tests C) X
abbrev map (f : Transform X Y) := Positive.Entire.Fill.map (tests C) f
abbrev unit (X : Pre C) := Positive.Entire.Fill.η (tests C) X

theorem fibrant (X : Pre C) : InjectiveFibrant (model X) :=
  Positive.Entire.Fill.fibrant _ _

theorem natural (f : Transform X Y) :
    (unit X).thenMap (map f) = f.thenMap (unit Y) :=
  Positive.Entire.Fill.natural _ _

theorem detect (f : Transform X Y)
    (k : ∀ t, KanObject (X.obj t)) (l : InjectiveFibrant Y)
    (h : ∀ R : Pre C, InjectiveFibrant R → HEquiv (f.into R)) (t) : HEquiv (f.val t) := by
  obtain ⟨g,rfl⟩ := l (replace X) (replace_mono X) (replace_vertical X) f
  have p (R : Pre C) (r : InjectiveFibrant R) : HEquiv (g.into R) :=
    HEquiv.cancel_right (Positive.Entire.into_equiv (replace_equiv X) r) (h R r)
  obtain ⟨s,e⟩ := (p _ (replace_fibrant k)).onto (Transform.id _).plain
  rw [← Transform.plain_forget s] at e
  let b := Transform.forget s
  have left : ((Positive.Row.fibrantModel X).maps _).cls (g.thenMap b).plain =
      ((Positive.Row.fibrantModel X).maps _).cls (Transform.id _).plain := e
  have right : (Y.maps Y).cls (b.thenMap g).plain = (Y.maps Y).cls (Transform.id _).plain :=
    (p Y l).one (congrArg (g.out _).components left)
  have v : HEquiv (g.val t) := ⟨b.val t,at_entry left t,at_entry right t⟩
  exact (replace_equiv X t).comp v

theorem changed (h : Pushout a b c d) (i : Mono a) (e : ∀ t, HEquiv (b.val t))
    (k : ∀ t, KanObject (Y.obj t)) (t) : HEquiv ((c.thenMap (unit T)).val t) := by
  apply detect _ k (fibrant _)
  intro R r
  exact (HEquiv.of_trivial (Positive.Entire.Fill.universal (tests C) T r
    (fun i => nomatch i))).comp (h.change i e r)

theorem on_kan (k : ∀ t, KanObject (X.obj t)) (t) : HEquiv ((unit X).val t) :=
  detect _ k (fibrant _) (fun _ r =>
    .of_trivial (Positive.Entire.Fill.universal (tests C) X r (fun i => nomatch i))) t

end Replacement

namespace Cobase
variable {X' Y' Z' : Pre C} {a' : Transform X' Y'} {b' : Transform X' Z'}

def change (p : Transform X X') (q : Transform Y Y') (r : Transform Z Z')
    (u : a.thenMap q = p.thenMap a') (v : b.thenMap r = p.thenMap b') :
    Transform (obj a b) (obj a' b') :=
  glue a b (q.thenMap (left a' b')) (r.thenMap (right a' b'))
    ((congrArg (fun f => f.thenMap (left a' b')) u).trans
      ((congrArg (fun f => p.thenMap f) (pushout a' b').comm).trans
        (congrArg (fun f => f.thenMap (right a' b')) v.symm)))

end Cobase
end
end SmallObject
end WeakUnits.Theta
