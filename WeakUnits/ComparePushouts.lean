module
public import WeakUnits.PresheafPushout

@[expose] public section

/-! # Mapping spaces for arbitrary models of an attaching pushout -/

namespace WeakUnits.Theta
open Site Positive
open Pasting (SimpIso)
noncomputable section

namespace SmallObject.Pushout
variable {C : Cat} {A B D K L : Pre C}
    {u : Transform A B} {v : Transform A D}
    {i : Transform B K} {j : Transform D K}
    {l : Transform B L} {r : Transform D L}

theorem identify (a : Pushout u v i j) (b : Pushout u v l r) :
    ∃ (q : Transform K L) (p : Transform L K),
      i.thenMap q = l ∧ j.thenMap q = r ∧ q.thenMap p = Transform.id K ∧
      p.thenMap q = Transform.id L := by
  obtain ⟨q,t,w⟩ := a.glue l r b.comm
  obtain ⟨p,x,y⟩ := b.glue i j a.comm
  refine ⟨q,p,t,w,a.unique ?_ ?_,b.unique ?_ ?_⟩
  · exact (congrArg (fun f => Transform.thenMap f p) t).trans x
  · exact (congrArg (fun f => Transform.thenMap f p) w).trans y
  · exact (congrArg (fun f => Transform.thenMap f q) x).trans t
  exact (congrArg (fun f => Transform.thenMap f q) y).trans w

theorem identify_mono {q : Transform K L} {p : Transform L K}
    (a : q.thenMap p = Transform.id K) : Mono q := by
  have e (x) (n) (s : (K.obj x).obj n) : (p.val x).app ((q.val x).app s) = s :=
    congrArg (fun f : Transform K K => (f.val x).app s) a
  exact fun x n s t h => (e x n s).symm.trans ((congrArg (p.val x).app h).trans (e x n t))

def identify_maps {q : Transform K L} {p : Transform L K}
    (a : q.thenMap p = Transform.id K) (b : p.thenMap q = Transform.id L) (T : Pre C) :
    SimpIso (L.maps T) (K.maps T) where
  to := q.into T
  inv := p.into T
  left t := congrArg (fun f : Transform L L => (f.into T).app t) b
  right t := congrArg (fun f : Transform K K => (f.into T).app t) a

end SmallObject.Pushout

end
end WeakUnits.Theta
