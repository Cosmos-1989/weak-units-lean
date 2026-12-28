module
public import WeakUnits.BoundedParts
public import WeakUnits.LargeFibrantPowers

@[expose] public section

/-! # Lifting against all monomorphisms from lifting on quotients of single simplices -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}

variable {P : Condition B X}

def Ready (P : Condition B X) : Prop :=
  ∀ (c : Code n) (s : Hom (shape c) B) (A : Part (shape c)) (u : Hom A.obj X),
    (∀ {p k} (x : A.obj.pt p k), P (s.app x.val) (u.app x)) →
    ∃ v : Hom (shape c) X, (incl A).comp v = u ∧
      ∀ {p k} (x : (shape c).pt p k), P (s.app x) (v.app x)

theorem Ready.total (h : Ready P) (a : Partial P) (e : ∀ b, a.Le b → b.Le a) (x : B.pt p k) :
    ∃ y, a.graph x y := by
  obtain ⟨c,g,j,t,rfl⟩ := contains x
  obtain ⟨v,d,r⟩ := h c g (a.pull g) (a.read g) (fun u => a.valid u.property.choose_spec)
  exact ⟨v.app t,e (a.enlarge g v j r d) (fun l => .inl l) (.inr ⟨t,rfl,rfl⟩)⟩

theorem Ready.extend (h : Ready P) (A : Part B) (g : Hom A.obj X)
    (l : ∀ {p k} (x : A.obj.pt p k), P x.val (g.app x)) :
    ∃ v : Hom B X, (incl A).comp v = g ∧ ∀ {p k} (x : B.pt p k), P x (v.app x) := by
  obtain ⟨a,u,e⟩ := (Partial.start A g l).maximal
  let v : Hom B X := {
    app := fun x => (h.total a e x).choose
    nat := fun b s x => a.unique (h.total a e _).choose_spec
      (a.stable b s (h.total a e x).choose_spec) }
  exact ⟨v,Hom.ext fun x => a.unique (h.total a e _).choose_spec (u ⟨x.property,rfl⟩),
    fun x => a.valid (h.total a e x).choose_spec⟩

theorem lift (h : ∀ t : Panel n, Lift t.part f) (A : Part B) : Lift A f := by
  intro a b e
  let P : Condition B X := fun x y => f.app y = b.app x
  have r : Ready P := by
    intro c s U g d
    obtain ⟨v,w,t⟩ := h ⟨c,U⟩ g (s.comp b) (Hom.ext d)
    exact ⟨v,w,fun x => app_eq t x⟩
  obtain ⟨v,d,u⟩ := r.extend A a (fun x => app_eq e x)
  exact ⟨v,d,Hom.ext u⟩

theorem trivial_iff : Trivial f ↔ ∀ t : Panel n, Lift t.part f :=
  ⟨fun h t => h ⟨_,t.part⟩ trivial,fun h t _ => lift h t.face⟩

end
end WeakUnits.Rezk.Kan.Basis
