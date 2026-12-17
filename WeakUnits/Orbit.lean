module
public import WeakUnits.MarkedRoutes

@[expose] public section

/-!
# The history system for a free three-computad

The laws below are consequences of swaps of actual square contexts.
The support used for observations remembers the drawing and a box
of that drawing, without imposing any global choice of coordinates.
-/
namespace WeakUnits.Rewriting.Marked
open Orders Histories
variable {P : Rules} {Z : Three P} {E : Type} {s t u : Script Z E}

abbrev Orbit (s : Script Z E) := { t // Reach s t }

def start (s : Script Z E) : Orbit s := ⟨s,Reach.refl _⟩
def order (x : Orbit s) := labels x.val
def read (x : Orbit s) := plain x.val
def adjacent (x y : Orbit s) := Move x.val y.val

theorem linked (x y : Orbit s) : Reach x.val y.val := x.property.symm.trans y.property

theorem nodup (nd : (labels s).Nodup) (x : Orbit s) : (order x).Nodup :=
  x.property.perm.nodup nd

theorem lift_path {n} (p : PathOf t u n) (h : Reach s t) (g : Reach s u) :
    Walk order adjacent n (⟨t,h⟩ : Orbit s) ⟨u,g⟩ := by
  induction p with
  | done => exact .done _
  | @next n x y z i j a b _ ih =>
    exact Walk.next (y := (⟨y,h.trans (.step a)⟩ : Orbit s)) (a := i) (b := j)
      a b (ih (h.trans (.step a)) g)

variable [DecidableEq E] {x y z : Orbit s}

theorem inject (nd : (labels s).Nodup) (h : order x = order y) : x = y := by
  obtain ⟨_,p⟩ := linked x y
  exact Subtype.ext (rigidity p (nodup nd x) h)

theorem forced (nd : (labels s).Nodup) {i j v} (f : Flip i j (order x) v)
    (g : Flip i j (order y) (order z)) : ∃ r, order r = v ∧ adjacent x r := by
  obtain ⟨r,e,h⟩ := force (u := y.val) (nodup nd x) (linked x z) f g
  exact ⟨⟨r,x.property.trans (.step h)⟩,e,h⟩

theorem system (nd : (labels s).Nodup) :
    Histories.System (order (s := s)) adjacent where
  reverse h := Move.reverse h
  unique _ _ e := inject nd e
  square := by
    intro a b c v _ _ _ _ h k f g _ _
    obtain ⟨r,e,t⟩ := forced nd f k
    rw [← e] at g
    obtain ⟨q,u,m⟩ := forced nd g h
    obtain rfl := inject nd u
    exact ⟨r,e,t,m⟩
  braid := by
    intro a b c d v w _ _ _ _ _ _ h k l f g j _ _ _
    obtain ⟨r,e,t⟩ := forced nd f l
    rw [← e] at g
    obtain ⟨q,u,m⟩ := forced nd g k
    rw [← u] at j
    obtain ⟨p,r',n⟩ := forced nd j h
    obtain rfl := inject nd r'
    exact ⟨r,q,e,u,t,m,n⟩
  paths x y := by
    obtain ⟨n,p⟩ := linked x y
    exact ⟨n,lift_path p _ _⟩
  nodup := nodup nd

def support (a : Action Z) (b : Σ D : Board P, D.Event) :=
  a.atSide false = b.1.state ∧ a.Support b.1 false b.2

omit [DecidableEq E] in
theorem observed {p q : List E} {i j : E} (nd : (labels s).Nodup)
    (h : adjacent x y) (e : order x = p ++ i::j::q) (g : order y = p ++ j::i::q) :
    ∃ l k a b c d, read x = l ++ a::b::k ∧ read y = l ++ c::d::k ∧
      l.length = p.length ∧ Swap a b c d := by
  have m := nodup nd x
  unfold adjacent at h
  unfold order at e g m
  obtain ⟨u,v,a,b,eq,rfl,rfl⟩ := expose e
  rw [eq] at h m
  obtain ⟨c,d,f,t⟩ := h.at_pair m g
  exact ⟨plain u,plain v,a,b,c,d,by rw [read,eq,plain_append]; rfl,
    by rw [read,f,plain_append]; rfl,by simp [labels,plain],t⟩

omit [DecidableEq E] in
theorem observations (nd : (labels s).Nodup) :
    Observations (order (s := s)) adjacent read support where
  stable := by
    intro x y p q a b i h e g hi
    obtain ⟨l,k,u,v,w,z,r,t,m,_⟩ := observed nd h e g
    rw [← m] at hi
    rw [r,t,List.getElem?_append_left hi,List.getElem?_append_left hi]
  disjoint := by
    intro x y p q a b h e g
    obtain ⟨l,k,u,v,w,z,r,t,m,d⟩ := observed nd h e g
    obtain ⟨D,f⟩ := Board.exists_state (u.atSide false)
    obtain ⟨i,b⟩ := Cube.support_nonempty f.symm
    refine ⟨u,w,by simp [r,← m],by simp [t,← m],⟨⟨D,i⟩,f.symm,b⟩,?_⟩
    exact fun _ h g => d.start.separate h.1 h.2 g.2

end WeakUnits.Rewriting.Marked
