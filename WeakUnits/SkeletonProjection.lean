module
public import WeakUnits.ThetaHeight

@[expose] public section

/-! # Every section of the lower skeleton descends uniquely along projection -/
namespace WeakUnits.Theta
open Site
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
    {x y z : C.Obj}

structure Basis (d : Height S) (H : Reduction C D) : Prop where
  low : ∀ x, d.low x ↔ ∃ y, H.i.obj y = x
  split : ∀ x, Split (H.projection x)

theorem thetaBasis (n : Nat) : Basis (height (n+1)) (Reduction.top n) :=
  ⟨Reduction.low_iff n,Reduction.projection_split n⟩

namespace Basis
variable (b : Basis d H)

theorem included (b : Basis d H) (w) : d.low (H.i.obj w) := (b.low _).mpr ⟨w,rfl⟩

include b
theorem unique {g g' : C.hom (H.i.obj (H.r.obj x)) z}
    (e : C.mul (H.projection x) g = C.mul (H.projection x) g') : g = g' := by
  obtain ⟨s,k⟩ := b.split x
  have t := congrArg (C.mul s) e
  rw [← C.assoc,← C.assoc,k,C.left,C.left] at t
  exact t

theorem in_sk (f : C.hom x z) :
    (d.sk z).has f ↔ ∃ g, C.mul (H.projection x) g = f := by
  rw [d.iff_factor]
  constructor
  · rintro ⟨y,l,u,v,rfl⟩
    obtain ⟨w,rfl⟩ := (b.low _).mp l
    obtain ⟨a,k,_⟩ := H.factor u
    exact ⟨C.mul (H.i.map a) v,(C.assoc _ _ _).symm.trans (congrArg (fun t => C.mul t v) k)⟩
  rintro ⟨g,rfl⟩
  exact ⟨_,b.included _,_,_,rfl⟩

omit b in
noncomputable def descend (b : Basis d H) (f : C.hom x z) (k : (d.sk z).has f) :=
  ((b.in_sk f).mp k).choose

theorem spec (f : C.hom x z) (k : (d.sk z).has f) :
    C.mul (H.projection x) (b.descend f k) = f := ((b.in_sk _).mp k).choose_spec

theorem low_descend {w : D.Obj} (f : C.hom (H.i.obj w) z) (k) :
    b.descend f k = C.mul (H.i.map (H.counit w)) f := by
  apply b.unique
  rw [b.spec,← C.assoc,H.triangle_i,C.left]

theorem source (f : C.hom x y) (g : C.hom y z) (k t) :
    b.descend (C.mul f g) k = C.mul (H.i.map (H.r.map f)) (b.descend g t) := by
  apply b.unique
  rw [b.spec,← C.assoc,← H.projection_natural,C.assoc,b.spec]

theorem target (f : C.hom x y) (g : C.hom y z) (k t) :
    b.descend (C.mul f g) k = C.mul (b.descend f t) g := by
  apply b.unique
  rw [b.spec,← C.assoc,b.spec]

end Basis
end WeakUnits.Theta
