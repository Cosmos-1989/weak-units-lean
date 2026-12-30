module
public import WeakUnits.PushoutTest

@[expose] public section

/-! # Pasting and cancelling ordinary pushouts of simplicial presheaves -/
namespace WeakUnits.Theta.SmallObject.Pushout
open Site
variable {C : Cat} {X Y Z T H E : Pre C}
    {a : Transform X Y} {b : Transform X Z} {c : Transform Y T} {d : Transform Z T}
    {p : Transform Y H} {q : Transform T E} {r : Transform H E}

theorem right_of_composite (s : Pushout a b c d)
    (u : Pushout (a.thenMap p) b r (d.thenMap q)) (e : p.thenMap r = c.thenMap q) :
    Pushout p c r q := by
  refine ⟨e,?_,?_⟩
  · intro M f g h
    have k : (a.thenMap p).thenMap f = b.thenMap (d.thenMap g) :=
      (congrArg (fun t => a.thenMap t) h).trans
        (congrArg (fun t => t.thenMap g) s.comm)
    obtain ⟨w,l,v⟩ := u.glue f (d.thenMap g) k
    refine ⟨w,l,s.unique ?_ v⟩
    exact (congrArg (fun t => t.thenMap w) e.symm).trans
      ((congrArg (fun t => p.thenMap t) l).trans h)
  intro M f g l v
  exact u.unique l (congrArg (fun t => d.thenMap t) v)

theorem composite (s : Pushout a b c d) (t : Pushout p c r q) :
    Pushout (a.thenMap p) b r (d.thenMap q) := by
  refine ⟨(congrArg (fun u => a.thenMap u) t.comm).trans
    (congrArg (fun u => u.thenMap q) s.comm),?_,?_⟩
  · intro M f g h
    obtain ⟨v,l,k⟩ := s.glue (p.thenMap f) g h
    obtain ⟨w,u,m⟩ := t.glue f v l.symm
    exact ⟨w,u,(congrArg (fun j => d.thenMap j) m).trans k⟩
  intro M f g u v
  apply t.unique u
  refine s.unique ?_ v
  exact (congrArg (fun j => j.thenMap f) t.comm.symm).trans
    ((congrArg (fun j => p.thenMap j) u).trans (congrArg (fun j => j.thenMap g) t.comm))

end WeakUnits.Theta.SmallObject.Pushout
