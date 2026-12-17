module
public import WeakUnits.PartAsObject
public import WeakUnits.SiteAttachment

@[expose] public section

/-! # Unions and intersections of horizontal subobjects -/
namespace WeakUnits.Theta.Site
variable {C : Cat} {X K : SetPre C} {A B D : Part X}

def Part.inter (A B : Part X) : Part X where
  has x := A.has x ∧ B.has x
  stable f _ h := ⟨A.stable f h.1,B.stable f h.2⟩

def Part.union (A B : Part X) : Part X where
  has x := A.has x ∨ B.has x
  stable f _ h := h.imp (fun k => A.stable f k) (fun k => B.stable f k)

theorem Part.left (A B : Part X) : Below A (A.union B) := fun _ h => .inl h
theorem Part.right (A B : Part X) : Below B (A.union B) := fun _ h => .inr h
theorem Part.fst (A B : Part X) : Below (A.inter B) A := fun _ h => h.1
theorem Part.snd (A B : Part X) : Below (A.inter B) B := fun _ h => h.2

namespace Label
variable (p : Label A K) (q : Label B K)

def Agree := ∀ {x} (s : X.obj x) (a : A.has s) (b : B.has s), p.val s a = q.val s b

theorem glue (h : p.Agree q) :
    ∃ r : Label (A.union B) K, r.restr (A.left B) = p ∧ r.restr (A.right B) = q := by
  classical
  let t {x} (s : X.obj x) (u : (A.union B).has s) :=
    if a : A.has s then p.val s a else q.val s (u.resolve_left a)
  have l {x} (s : X.obj x) (a : A.has s) : t s (.inl a) = p.val s a := dite_eq_left a
  have r {x} (s : X.obj x) (b : B.has s) : t s (.inr b) = q.val s b := by
    by_cases a : A.has s
    · exact (l s a).trans (h s a b)
    exact dite_eq_right a
  refine ⟨⟨t,?_⟩,Label.ext l,Label.ext r⟩
  intro x y f s u
  cases u with
  | inl a => exact (l _ (A.stable f a)).trans ((p.natural _ _ _).trans (congrArg _ (l s a).symm))
  | inr b => exact (r _ (B.stable f b)).trans ((q.natural _ _ _).trans (congrArg _ (r s b).symm))

theorem union_ext {r t : Label (A.union B) K}
    (l : r.restr (A.left B) = t.restr (A.left B))
    (u : r.restr (A.right B) = t.restr (A.right B)) : r = t :=
  Label.ext fun s g => g.elim (fun a => at_eq l s a) (fun b => at_eq u s b)

end Label

theorem Lifts.union {L : SetPre C} {p : NatMap K L}
    (t : Lifts p (A.snd B)) : Lifts p (A.left B) := by
  intro a b e
  obtain ⟨r,h,g⟩ := t (a.restr (A.fst B)) (b.restr (A.right B))
    (congrArg (fun m => Label.restr m (A.fst B)) e)
  obtain ⟨k,l,u⟩ := a.glue r (fun s i j => (Label.at_eq h s ⟨i,j⟩).symm)
  exact ⟨k,l,Label.union_ext
    ((congrArg (fun t => Label.post t p) l).trans e)
    ((congrArg (fun t => Label.post t p) u).trans g)⟩

theorem Exact.binary_union {T : Pre C} (h : Exact T (A.inter B) B) :
    Exact T A (A.union B) := ⟨A.left B,fun u => Lifts.union (h.choose_spec u)⟩

end WeakUnits.Theta.Site
