module
public import WeakUnits.Moves

@[expose] public section

/-!
# Lifting local peaks

At a common source a given move and a requested neighbouring
transposition coincide, are disjoint, or use three consecutive names.
Only the last case uses the cube theorem.
-/
namespace WeakUnits.Rewriting.Marked
open Orders

variable {P : Rules} {Z : Three P} {E : Type} {R : E → E → Prop}
  {s t : Script Z E} {a b c d : E} {v : List E}

inductive Peak (R : E → E → Prop) (s t : Script Z E) (v : List E) : Prop
  | same : labels t = v → Peak R s t v
  | square {i j : E} {u : List E} :
      R i j → Flip i j (labels t) u →
      (∀ r, Move t r → labels r = u → ∃ x, labels x = v ∧ Move s x ∧ Move x r) →
      Peak R s t v
  | braid {i j k l : E} {u w : List E} :
      R i j → R k l → Flip i j (labels t) u → Flip k l u w →
      (∀ r z, Move t r → labels r = u → Move r z → labels z = w →
        ∃ x y, labels x = v ∧ Move s x ∧ Move x y ∧ Move y z) →
      Peak R s t v

theorem Peak.later (x : E × Action Z) (nd : (labels (x::t)).Nodup)
    (p : Peak R s t v) : Peak R (x::s) (x::t) (x.1::v) := by
  cases p with
  | same e => exact .same (congrArg (List.cons _) e)
  | square a h g =>
    refine .square a (.later x.1 h) ?_
    intro r u e
    obtain ⟨r,rfl,t,f⟩ := u.pop nd e
    obtain ⟨z,rfl,w,y⟩ := g r f t
    exact ⟨x::z,rfl,.later _ w,.later _ y⟩
  | braid a b h k g =>
    refine .braid a b (.later x.1 h) (.later x.1 k) ?_
    intro r z u e m d
    have nd' := u.perm.nodup nd
    obtain ⟨r,rfl,t,f⟩ := u.pop nd e
    obtain ⟨z,rfl,j,l⟩ := m.pop nd' d
    obtain ⟨p,q,rfl,w,y,i⟩ := g r z f t l j
    exact ⟨x::p,x::q,rfl,.later _ w,.later _ y,.later _ i⟩

variable {A B C D F : Action Z}

theorem Peak.first (g : Swap A B C D) (h : R a b) (k : R b d)
    (tr : ∀ x y z, R x y → R y z → R x z)
    (nd : (labels ((b,C)::(a,D)::(d,F)::s)).Nodup) :
    Peak R ((a,A)::(b,B)::(d,F)::s) ((b,C)::(a,D)::(d,F)::s) (a::d::b::labels s) := by
  refine .braid (tr _ _ _ h k) k (.later b (.first _)) (.first _) ?_
  intro r z u e m p
  have nd' := u.perm.nodup nd
  obtain ⟨r,rfl,t,f⟩ := u.pop nd e
  obtain ⟨g',h',rfl,v⟩ := f.front (List.nodup_cons.mp nd).2 t
  obtain ⟨i,j,rfl,w⟩ := m.front nd' p
  obtain ⟨o,q,l,alpha,beta,gamma⟩ := g.braid v w
  exact ⟨(a,A)::(d,o)::(b,q)::s,(d,i)::(a,l)::(b,q)::s,rfl,
    .later _ (.first _ _ _ alpha),.first _ _ _ beta,.later _ (.first _ _ _ gamma)⟩

theorem Peak.second (g : Swap A B C D) (h : R a b) (k : R c a)
    (tr : ∀ x y z, R x y → R y z → R x z)
    (nd : (labels ((c,F)::(b,C)::(a,D)::s)).Nodup) :
    Peak R ((c,F)::(a,A)::(b,B)::s) ((c,F)::(b,C)::(a,D)::s) (a::c::b::labels s) := by
  refine .braid (tr _ _ _ k h) k (.first _) (.later b (.first _)) ?_
  intro r z u e m p
  have nd' := u.perm.nodup nd
  obtain ⟨g',h',rfl,v⟩ := u.front nd e
  obtain ⟨r,rfl,t,f⟩ := m.pop nd' p
  obtain ⟨i,j,rfl,w⟩ := f.front (List.nodup_cons.mp nd').2 t
  obtain ⟨o,q,l,alpha,beta,gamma⟩ := g.other_braid v w
  exact ⟨(a,o)::(c,q)::(b,B)::s,(a,o)::(b,l)::(c,j)::s,rfl,
    .first _ _ _ alpha,.later _ (.first _ _ _ beta),.first _ _ _ gamma⟩

end WeakUnits.Rewriting.Marked
