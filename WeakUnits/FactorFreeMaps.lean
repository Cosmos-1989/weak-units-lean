module
public import WeakUnits.GlobularTest

@[expose] public section

/-! # Recovering maps of free skeletons from their composite into the ambient nerve -/
namespace WeakUnits.Theta.GlobularTest
open Site
noncomputable section
variable {C : Cat} {S : Support C} {L H M N : SetPre C} {I : Type}
    {z w : C.Obj} {d : GlobeFaces S z w} {l : NatMap L H} {t : I → H.obj w}
    {a : I → Bool → L.obj z}
theorem Free.agree (h : Free d l t a) (v : Strict S M) {p q : NatMap H M}
    (e : l.seq p = l.seq q) (b : ∀ i, p.app (t i) = q.app (t i)) : p = q := by
  have k (i r) : M.res (d.face r) (q.app (t i)) = (l.seq q).app (a i r) :=
    (q.natural _ _).symm.trans (congrArg q.app (h.sides i r))
  obtain ⟨m,_,_,u⟩ := h.universal v (l.seq q) (fun i => q.app (t i)) k
  exact (u p (fun x => congrArg (fun f : NatMap L M => f.app x) e) b).trans
    (u q (fun _ => rfl) (fun _ => rfl)).symm

/-- A map to a larger target factors through a strict subobject as soon
as the old part and each generator land there. -/
theorem Free.factor (h : Free d l t a) (v : Strict S M) (r : Strict S N)
    (j : NatMap M N) (mono : ∀ {x}, Function.Injective (@j.app x))
    (p : NatMap H N) (q : NatMap L M) (b : I → M.obj w)
    (old : l.seq p = q.seq j) (new : ∀ i, p.app (t i) = j.app (b i)) :
    ∃ u : NatMap H M, (l.seq u = q ∧ ∀ i, u.app (t i) = b i) ∧
      u.seq j = p ∧ ∀ f : NatMap H M, f.seq j = p → f = u := by
  have k (i e) : M.res (d.face e) (b i) = q.app (a i e) := by
    apply mono
    rw [j.natural,← new,← p.natural,h.sides]
    exact congrArg (fun f : NatMap L N => f.app (a i e)) old
  obtain ⟨u,s,y,_⟩ := h.universal v q b k
  have t₀ : l.seq u = q := NatMap.ext s
  have g : u.seq j = p := h.agree r
    ((congrArg (fun f => NatMap.seq f j) t₀).trans old.symm)
    (fun i => (congrArg j.app (y i)).trans (new i).symm)
  exact ⟨u,⟨t₀,y⟩,g,fun f eq => NatMap.ext fun x =>
    mono (congrArg (fun a : NatMap H N => a.app x) (eq.trans g.symm))⟩

end
end WeakUnits.Theta.GlobularTest
