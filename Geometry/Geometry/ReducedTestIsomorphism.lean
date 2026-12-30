module
public import Geometry.ReducedTestCategory

@[expose] public section

/-! # Transport of the whole category along the projection of shapes -/
namespace WeakUnits.Geometry.Subdivision.ReducedTests
open CategoryTheory
open Theta Theta.Site Theta.Collapse Theta.Dimension StrictTower
noncomputable section
variable {n : ℕ} {X : SetPre (theta n)} {x : (theta n).Obj} {a : X.obj x}
variable {V : Cartesian} (D : Description V n) {A : V.Obj} (b : V.Hom (D.shape x) A)
    (k : Effective (D.tests.nerve A))
theorem read_write (p : StrictReductions.Factor D b) :
    (encode D b k).obj ((decode D b).obj p) = p := by
  rcases p with ⟨y,f,c,h,u⟩
  obtain ⟨g,rfl⟩ := D.on_full f
  simp only [encode,decode,D.on_decode]

theorem write_read (p : Decomposition (D.tests.nerve A) (sectionOf D b)) :
    (decode D b).obj ((encode D b k).obj p) = p := by
  rcases p with ⟨y,f,c,h,u⟩
  simp only [encode,decode,D.decode_on]

include k in
theorem decode_iso : (decode D b).IsIso where
  bijective_obj := ⟨Function.LeftInverse.injective (read_write D b k),
    Function.RightInverse.surjective (write_read D b k)⟩
  faithful := ⟨by
    intro p q f g h
    have w : D.decode f.val = D.decode g.val :=
      congrArg (fun t : (decode D b).obj p ⟶ (decode D b).obj q => t.val) h
    exact Subtype.ext ((D.on_decode _).symm.trans ((congrArg D.on w).trans (D.on_decode _)))⟩
  full := ⟨by
    intro p q g
    have h : (theta n).mul (D.decode p.map) g.val = D.decode q.map := g.property.1
    have w := congrArg D.on h
    erw [D.on_mul,D.on_decode,D.on_decode] at w
    exact ⟨⟨D.on g.val,w,g.property.2⟩,Subtype.ext (D.decode_on _)⟩⟩

def strictComparison (k : Effective (D.tests.nerve A)) :
    IsoCat (StrictReductions.Factor D b)
      (Decomposition (D.tests.nerve A) (sectionOf D b)) :=
  letI := decode_iso D b k
  (decode D b).asIsomorphism

variable {u : (theta (n+1)).Obj} (c : X.obj ((Reduction.top n).r.obj u))
local notation "R" => Reduction.top n

local instance upperCat : SmallCategory (Projected.upper X u c) :=
  reducedCategory (X := X.pull (R).r) (x := u) (a := c)

def lift : Projected.lower X u c ⥤ Projected.upper X u c where
  obj := Projected.lift
  map f := ⟨(R).i.map f.val,(Projected.triangle f.val).mpr f.property⟩
  map_id p := Subtype.ext ((R).i.ident p.shape)
  map_comp f g := Subtype.ext ((R).i.comp f.val g.val)

instance lift_iso : (lift (u := u) c).IsIso where
  bijective_obj := ⟨Projected.lift_injective,Projected.lift_surjective⟩
  faithful := ⟨by
    intro p q f g e
    apply Subtype.ext
    apply (Reduction.inclusion n).faithful
    exact congrArg (fun t : (lift c).obj p ⟶ (lift c).obj q => t.val) e⟩
  full := ⟨by
    intro p q g
    obtain ⟨f,h,w,-⟩ := Projected.recover (p := p) (q := q) g.val g.property
    exact ⟨⟨f,h⟩,Subtype.ext w⟩⟩

def liftComparison : IsoCat (Projected.lower X u c) (Projected.upper X u c) :=
  (lift (u := u) c).asIsomorphism

def fullComparison (D : Description V n) {A : V.Obj} (u : (theta (n+1)).Obj)
    (a : V.Hom (D.shape ((R).r.obj u)) A) (k : Effective (D.tests.nerve A)) :
    IsoCat (StrictReductions.Factor D a) (Projected.upper (D.tests.nerve A) u (sectionOf D a)) :=
  (strictComparison D a k).trans (liftComparison (u := u) (sectionOf D a))

end
end WeakUnits.Geometry.Subdivision.ReducedTests
