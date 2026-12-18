module
public import WeakUnits.ParallelFaces
public import WeakUnits.TruncatedEquivalence
public import WeakUnits.CompletedEquivalence

@[expose] public section

/-! # Coskeleton preserves homotopy equivalences between injectively fibrant diagrams -/
namespace WeakUnits.Theta
open Site
open Pasting (Simp Map KanObject KanFibration TrivialFibration Truncated SimpIso HEquiv Homotopic)
variable {C : Cat} {S : Support C} {d : Height S}
    {x y z w : C.Obj} {K L : SetPre C} {X Y : Pre C} {n : Nat}
noncomputable section

namespace Height
variable (d : Height S)

def slide (u : (X.maps Y).obj 1) (p : ((d.right X).obj w).obj n) (r : Pasting.Arrow n 1) :
    ((d.right Y).obj w).obj n where
  val f h := (u.val _).app (p.val f h,r)
  natural a f h := (congrArg (fun t => (u.val _).app (t,r)) (p.natural a f h)).trans
    (u.natural a (p.val f h,r))

theorem same {f g : Transform X Y} (e : (X.maps Y).cls f.plain = (X.maps Y).cls g.plain)
    (w : C.Obj) : Homotopic ((d.map f).val w) ((d.map g).val w) := by
  have h {s t : (X.maps Y).obj 0} (l : Components.Path (X.maps Y).edges s t) :
      Homotopic ((d.map (Transform.forget s)).val w) ((d.map (Transform.forget t)).val w) := by
    induction l with
    | step v =>
      obtain ⟨u,rfl,rfl⟩ := v
      exact .step ⟨d.slide u,fun a p r => Label.ext fun f k =>
        (u.val _).natural a (p.val f k,r),fun _ => rfl,fun _ => rfl⟩
    | rev _ i => exact i.symm
    | concat _ _ i j => exact i.trans j
  exact h (Quotient.exact e)

theorem map_equiv {f : Transform X Y} (k : InjectiveFibrant X) (l : InjectiveFibrant Y)
    (e : ∀ w, HEquiv (f.val w)) (w : C.Obj) : HEquiv ((d.map f).val w) := by
  obtain ⟨t,j⟩ := (Positive.Entire.into_equiv (f := f) e k).onto (Transform.id X).plain
  let g := Transform.forget t
  rw [← Transform.plain_forget t] at j
  have i : (Y.maps Y).cls (g.thenMap f).plain = (Y.maps Y).cls (Transform.id Y).plain :=
    (Positive.Entire.into_equiv (f := f) e l).one (congrArg (f.out X).components j)
  exact ⟨(d.map g).val w,d.same (f := f.thenMap g) (g := Transform.id X) j w,d.same i w⟩
end Height

end
end WeakUnits.Theta
