module
public import WeakUnits.LocalEquivalence

@[expose] public section

/-! # One endomorphism over each image identity suffices in every fibre -/
namespace WeakUnits.Cells.StrictMap
universe u
variable {A B : Four.{u}} {f : StrictMap A B}
/-- For each object in each hom, some endomorphism has an image
acting as a two-sided unit. There is no condition on the chosen
endomorphism in the source. -/
def HasPreimage {B C : Type u} {d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {b : FaceMap S T} {X : Layer S} {Y : Layer T}
    {U : Layer X.next} {V : Layer Y.next} (p : Step b X Y) (q : Step p.next U V)
    (i : Fin w) (h : i.val = d) (R' : Parallel V) : Prop :=
  ∀ a (x : X.X a), ∃ s : Hom U x x, Acts V i h R' (x := p.val a x) (q.val _ s)

structure LocalUnits (f : StrictMap A B) : Prop where
  one : HasPreimage (onObjects f.obj) f.one 0 rfl B.rel1
  two : HasPreimage f.one f.two 1 rfl B.rel2
  three : HasPreimage f.two f.three 2 rfl B.rel3
  four : HasPreimage f.three f.four 3 rfl B.equal4

theorem Unital.preimages (h : Unital f) (e : A.IdentityClasses) : LocalUnits f := by
  constructor
  · intro a x
    obtain ⟨s,b⟩ := e.1 a x
    exact ⟨s,h.one a x s b⟩
  · intro a x
    obtain ⟨s,b⟩ := e.2.1 a x
    exact ⟨s,h.two a x s b⟩
  · intro a x
    obtain ⟨s,b⟩ := e.2.2.1 a x
    exact ⟨s,h.three a x s b⟩
  · intro a x
    obtain ⟨s,b⟩ := e.2.2.2 a x
    exact ⟨s,h.four a x s b⟩

theorem LocalUnits.unital (m : LocalUnits f) (c : Coherent B) : Unital f := by
  have t := f.three.sendsUnits_of_lift f.four c.top (fun a _ _ => congrArg (f.four.val a)) m.four
  have k := f.two.sendsUnits_of_lift f.three c.three (f.three.respects_adjacent f.four t) m.three
  have j := f.one.sendsUnits_of_lift f.two c.two (f.two.respects_adjacent f.three k) m.two
  exact ⟨(onObjects f.obj).sendsUnits_of_lift f.one c.one
    (f.one.respects_adjacent f.two j) m.one,j,k,t⟩

theorem unit_preimages (f : StrictMap A B) (e : A.IdentityClasses) (c : Coherent B) :
    Unital f ↔ LocalUnits f :=
  ⟨fun h => h.preimages e,fun h => h.unital c⟩

end WeakUnits.Cells.StrictMap
