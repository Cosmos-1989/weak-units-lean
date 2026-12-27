module
public import WeakUnits.EnrichedRectification

@[expose] public section

/-! # Strict extension of indexed maps from trivial restriction on the row mapping spaces -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow TrivialFibration HEquiv)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N T R S : Target J C}
namespace Enriched

open Bar.Incoming
variable (r : (pair M T).hoend.obj 0)

theorem ext {f g : Change M T}
    (e : ∀ a x n (t : ((M.obj a).obj x).obj n),
      ((f.val a).val x).app t = ((g.val a).val x).app t) : f = g := by
  cases f
  cases g
  cases funext fun a => Transform.ext (e a)
  rfl

theorem rectify_coherent (d : Change M T) : rectify (coherent d) = thenMap d T.unit := by
  apply ext
  intro a x n s
  apply Cone.ext
  intro m p u
  let q := p.post (dom a)
  let z := ((M.obj a).obj x).act u s
  let v := ((d.val a).val x).app z
  have eq : J.mul q.long p.last.arrow = p.first.arrow := p.long.property
  exact (congrArg ((T.res q.long).val x).app (d.natural p.last.arrow z)).trans
    ((T.mul q.long p.last.arrow v).trans
      ((congrArg (fun f => ((T.res f).val x).app v) eq).trans
        (congrArg ((T.res p.first.arrow).val x).app (((d.val a).val x).natural u s))))

theorem rectify_pre (i : Change L M) :
    rectify ((restrict i T).induce.app r) = thenMap i (rectify r) := by
  apply ext
  intro a x n s
  apply Cone.ext
  intro m p u
  exact congrArg (value r (p.post (dom a)))
    ((i.natural p.last.arrow _).trans
      (congrArg ((M.res p.last.arrow).val x).app (((i.val a).val x).natural u s)))

theorem lift (i : Change L M) (k : Injective T)
    (l : ∀ a b, TrivialFibration ((i.val b).into (T.obj a))) (d : Change L T) :
    ∃ f : Change M T, thenMap i f = d := by
  obtain ⟨s⟩ := Target.splits k
  have w : TrivialFibration (restrict i T).induce := Bar.Bifunctor.NatMap.trivial l
  obtain ⟨t⟩ := Pasting.TrivialFibration.contracts w
  let b := t.sectionMap.app (coherent d)
  have e : thenMap i (rectify b) = thenMap d T.unit :=
    (rectify_pre b i).symm.trans
      ((congrArg rectify (t.right (coherent d))).trans (rectify_coherent d))
  refine ⟨thenMap (rectify b) s.map,?_⟩
  change thenMap (thenMap i (rectify b)) s.map = d
  rw [e]
  exact ext fun _ _ _ _ => s.retract _

end Enriched
end
end WeakUnits.Theta.Indexed
