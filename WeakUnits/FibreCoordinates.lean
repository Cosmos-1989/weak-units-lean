module
public import WeakUnits.CartesianFibres

@[expose] public section

/-! # Recognizing a product decomposition by a coordinate on each fibre -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Coordinates
open Arc (fibre)

def joint (p : Map X A) (g : Map X Y) : Map X (times A Y) :=
  ⟨fun x => (p.app x,g.app x),fun u x => Prod.ext (p.natural u x) (g.natural u x)⟩

def base (A Y : Simp) : Map (times A Y) A := ⟨Prod.fst,fun _ _ => rfl⟩
def read (A Y : Simp) : Map (times A Y) Y := ⟨Prod.snd,fun _ _ => rfl⟩

theorem base_kan (A : Simp) (k : KanObject Y) : KanFibration (base A Y) := by
  intro S U V i w t s e
  obtain ⟨u,m⟩ := k i w (t.post (read A Y))
  exact ⟨⟨fun z h => (s.val z h,u.val z h),fun a z h => Prod.ext (s.natural a z h) (u.natural a z h)⟩,
    PartialMap.ext fun z h => Prod.ext (val_eq e z h).symm (val_eq m z h),rfl⟩

def extract (Y : Simp) (a : A.obj 0) : SimpIso (fibre (base A Y) a).toSimp Y where
  to := ⟨fun t => t.val.2,fun _ _ => rfl⟩
  inv := ⟨fun t => ⟨(A.constant a _,t),rfl⟩,
    fun u _ => Subtype.ext (Prod.ext (A.constant_natural a u).symm rfl)⟩
  left t := Subtype.ext (Prod.ext t.property.symm rfl)
  right _ := rfl

variable (p : Map X A) (g : Map X Y)
def Gives : Prop := ∀ a, HEquiv ((fibre p a).incl.thenMap g)

theorem criterion (l : KanFibration p) (k : KanObject A) (u : KanObject Y) :
    Gives p g ↔ HEquiv (joint p g) := by
  have w : ∀ {m} (x : X.obj m), (base A Y).app ((joint p g).app x) = (identity A).app (p.app x) :=
    fun _ => rfl
  have e : HEquiv (identity A) := ⟨identity _,.refl _,.refl _⟩
  constructor
  · intro h
    apply MappingPath.by_fibres p (base A Y) w l (base_kan _ u) k k e
    exact fun a => HEquiv.cancel_right (HEquiv.of_iso (extract Y a)) (h a)
  intro h a
  exact (Over.equiv p (base A Y) w (x := a) rfl l (base_kan _ u) k k h e).comp
    (.of_iso (extract Y a))

end Coordinates
end WeakUnits.Pasting
