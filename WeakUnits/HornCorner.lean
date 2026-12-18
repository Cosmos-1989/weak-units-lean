module
public import WeakUnits.HornSweep
public import WeakUnits.PathFibre

@[expose] public section

/-! # Relative endpoint lifting by the horn test -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Horn
variable {i j : Nat}

open Track PathObject
variable {p : Map X Y}

theorem endpoint (h : Fills p) (i : Fin 2) :
    TrivialFibration (corner p i) := by
  apply Skeleta.trivial_iff.mpr
  intro n a z w
  let j : Below (Skeleta.boundary n) (full _) := Skeleta.attachBoundary n
  let b := z.post (Fork.first p (ev Y i))
  let q := z.post (Fork.last p (ev Y i))
  have y : (PathObject.trace a).EqualOn (Track.edge b i) := by
    rintro m ⟨x,t⟩ l ⟨_,e⟩
    change t = const i m at e
    subst t
    exact congrArg Fork.Pair.fst (val_eq w x l)
  let l := (PathObject.trace a).glue _ y
  have e : l.post p = (PathObject.trace q).restr (includeEnd j i) := by
    apply PartialMap.ext
    rintro m ⟨x,t⟩ (r|⟨v,e⟩)
    · exact (congrArg p.app ((PathObject.trace a).first _ y (x,t) r)).trans
        (congrArg (fun c : (path Y).obj m => c.app (m := m) (t,Arrow.ident m))
          (congrArg Fork.Pair.snd (val_eq w x r)))
    change t = const i m at e
    subst t
    exact (congrArg p.app ((PathObject.trace a).second _ y (x,const i m) ⟨v,rfl⟩)).trans
      (z.val x v).meet
  obtain ⟨t,c,d⟩ := Horn.trace h n i l (PathObject.trace q) e
  have f := trace_pack t
  have k : (pack t).post (paths p) = q :=
    trace_inj ((congrArg (fun a => PartialMap.post a p) f).trans d)
  have g : (pack t).post (ev X i) = b := by
    apply (congrArg (fun a => along a i) f).trans
    exact PartialMap.ext fun x r =>
      (val_eq c (x,const i _) (.inr ⟨r,rfl⟩)).trans
        ((PathObject.trace a).second _ y (x,const i _) ⟨r,rfl⟩)
  have m : t.restr (mono j) = PathObject.trace a :=
    PartialMap.ext fun x r => (val_eq c x (.inl r)).trans
      ((PathObject.trace a).first _ y _ r)
  exact ⟨pack t,trace_inj ((congrArg (fun a => a.restr (mono j)) f).trans m),
    PartialMap.ext fun x l => Fork.Pair.ext (val_eq g x l) (val_eq k x l)⟩

end Horn
end WeakUnits.Pasting
