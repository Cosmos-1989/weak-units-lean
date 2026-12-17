module
public import WeakUnits.BoardReading

@[expose] public section

/-! # Substitution of parallel top labels and coherence on subintervals -/
namespace WeakUnits.Interval.Stack.Label
open Theta Pasting Cutting Words
variable {G C : Type} {M : Model G C} {K : Book M}
    {A B D : Category C} {T : Stack B D} {X Y : Board} {p q : Label T Y}

theorem Same.slice (h : p.Same q) {x} (v : Enriched.Pick (S := theta 1) x Y) (k hk) :
    p.slice v k k (Nat.le_refl _) hk = q.slice v k k (Nat.le_refl _) hk := by
  apply Chain.eq_edge
  · intro j
    rw [slice_edge,slice_edge,Chain.vertices,Chain.vertices]
    exact congrArg B.unit (h.2 j _ ((Hom.outer (v j)).bound k hk))
  rw [Chain.total_src,Chain.total_src,slice_vertex,slice_vertex]
  exact h.1 _ _

theorem Same.pull (h : p.Same q) (f : Hom X Y) : (p.pull f).Same (q.pull f) := by
  refine ⟨fun i hi => h.1 _ (f.outer.bound i hi),?_⟩
  intro i k hk
  unfold Chain.vertex
  rw [slice_outer,slice_outer,h.slice]

theorem substituted {w : Place Y → C}
    (trivialObj : ∀ i j : D.Obj, i = j)
    (h : ∀ j, (p.string j).Parallel (fun k => w ⟨j,k⟩)) :
    ∃ q, p.Same q ∧ q.tile = w := by
  let v := fun j => (h j).realize.choose
  have e (j) := (h j).realize.choose_spec
  let q : Label T Y := {
    obj := p.obj
    col := v
    src := by
      intro j
      exact trivialObj _ _
    dst := by
      intro j
      exact trivialObj _ _ }
  exact ⟨q,⟨fun _ _ => rfl,fun j => (e j).2⟩,
    funext fun i => congrFun (e i.1).1 i.2⟩

theorem join_parts (f : Hom X Y) (u : (Support.thetaSystem 2).active f)
    (h : p.Same q) :
    p.combine q.tile = (p.pull f).combine (fun i => p.portion f i q.tile) := by
  have e : (fun i => p.portion f i q.tile) = (q.pull f).tile := funext (h.portion_eq f)
  rw [e,(h.pull f).combine_eq,h.combine_eq,q.principal u]

theorem combined (S : Stack A B) (H : Attached K A)
    (trivialObj : ∀ i j : D.Obj, i = j)
    {f : Hom X Y} (u : (Support.thetaSystem 2).active f)
    (v : K.Samples p.tile) :
    p.combine (Book.first v) = (p.pull f).combine (fun i => p.portion f i (Book.first v)) ∧
    p.combine (Book.last v) = (p.pull f).combine (fun i => p.portion f i (Book.last v)) := by
  have t (j) := Chain.parallel S H (p := p.string j) (fun k => v ⟨j,k⟩)
  obtain ⟨q,e,a⟩ := substituted (p := p) (w := Book.first v) trivialObj (fun j => (t j).1)
  obtain ⟨r,g,b⟩ := substituted (p := p) (w := Book.last v) trivialObj (fun j => (t j).2)
  rw [← a,← b]
  exact ⟨join_parts _ u e,join_parts _ u g⟩

end WeakUnits.Interval.Stack.Label
