module
public import WeakUnits.SpanCriterion

@[expose] public section

/-! # Coherent comparison isomorphisms for the two given functors -/

namespace WeakUnits.Ordinary
universe u v w z
variable {A : Category.{u,v}} {B : Category.{w,z}} {F : Fun A B} {G : Fun B A}
noncomputable section

/-- The unit and the inverse of the counit, with the two triangle
identities written as equalities after whiskering. -/
structure AdjointPair (F : Fun A B) (G : Fun B A) where
  left : ∀ a, Iso A a (G.obj (F.obj a))
  right : ∀ b, Iso B b (F.obj (G.obj b))
  left_nat : ∀ {a b} (f : A.Hom a b),
    A.mul f (left b).to = A.mul (left a).to (G.map (F.map f))
  right_nat : ∀ {a b} (f : B.Hom a b),
    B.mul f (right b).to = B.mul (right a).to (F.map (G.map f))
  first : ∀ a, F.map (left a).to = (right (F.obj a)).to
  second : ∀ b, G.map (right b).to = (left (G.obj b)).to

def AdjointPair.swap (p : AdjointPair F G) : AdjointPair G F :=
  ⟨p.right,p.left,p.right_nat,p.left_nat,p.second,p.first⟩

theorem AdjointPair.equivalence (p : AdjointPair F G) : Equivalence F := by
  refine ⟨fun a b => ⟨?_,full_of_composite F G p.left
    (fun v => conjugate (fun x => F.obj (G.obj x)) (fun t => F.map (G.map t))
      p.right p.right_nat v) a b⟩,fun b => ⟨G.obj b,⟨p.right b⟩⟩⟩
  intro x y e
  apply (p.left _).cancel
  rw [p.left_nat,p.left_nat,e]

theorem FullyFaithful.lift_iso (h : FullyFaithful F) {x y : A.Obj}
    (p : Iso B (F.obj x) (F.obj y)) : ∃ i : Iso A x y, F.map i.to = p.to := by
  obtain ⟨f,a⟩ := (h x y).2 p.to
  obtain ⟨g,b⟩ := (h y x).2 p.inv
  refine ⟨⟨f,g,(h _ _).1 ?_,(h _ _).1 ?_⟩,a⟩
  · rw [F.mul,a,b,F.one,p.unit]
  rw [F.mul,b,a,F.one,p.counit]

theorem adjoint_pair (h : FullyFaithful F)
    (q : ∀ b, Iso B b (F.obj (G.obj b)))
    (s : ∀ {a b} (f : B.Hom a b), B.mul f (q b).to = B.mul (q a).to (F.map (G.map f))) :
    Nonempty (AdjointPair F G) := by
  let p a := Classical.choose (h.lift_iso (q (F.obj a)))
  have e a : F.map (p a).to = (q (F.obj a)).to := Classical.choose_spec (h.lift_iso _)
  refine ⟨⟨p,q,?_,s,e,?_⟩⟩
  · intro a b f
    apply (h _ _).1
    rw [F.mul,F.mul,e,e,s]
  intro b
  apply (h _ _).1
  rw [e]
  have t := congrArg (B.mul (q b).inv) (s (q b).to)
  rw [← B.assoc,← B.assoc,(q b).counit,B.left,B.left] at t
  exact t.symm

end
end WeakUnits.Ordinary
