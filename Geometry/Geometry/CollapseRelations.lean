module
public import Geometry.StrictSetSite
public import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer

@[expose] public section

/-! # Relations equating the lowered generators to identities on their immediate sides -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Dimension Theta.Dimension.Quotients
namespace CollapseQuotient
variable {C : Theta.Cat} {n : ℕ} {x y z : (theta n).Obj}

variable {X Y : SetPre (theta n)} (a : X.obj x)
open Theta.GlobularTest (Drops UniversalQuotient drops_iff)

/-- An equation on a generating globe. A section of the immediate collapse
chooses a side. All such choices enter the same presentation. -/
structure Relation {X : SetPre (theta n)} {x} (a : X.obj x) where
  g : (theta n).Obj
  i : (theta n).hom g x
  globe : (Support.thetaSystem n).globe g
  inert : (Support.thetaSystem n).inert i
  loss : Drops (Support.thetaSystem n) X (X.res i a)
  face : (theta n).Obj
  down : (theta n).hom g face
  side : (theta n).hom face g
  adjacent : (Support.thetaSystem n).size g = (Support.thetaSystem n).size face + 1
  embedded : (Support.thetaSystem n).inert side
  section_eq : (theta n).mul side down = (theta n).unit face

def identityOn (r : Relation a) := (theta n).mul r.down ((theta n).mul r.side r.i)

def Equations (Y : SetPre (theta n)) (b : Y.obj x) : Prop :=
  ∀ r : Relation a, Y.res r.i b = Y.res (identityOn a r) b

theorem equations_iff (b : Y.obj x) :
    Equations a Y b ↔
    ∀ {g} (i : (theta n).hom g x), (Support.thetaSystem n).globe g →
      (Support.thetaSystem n).inert i → Drops (Support.thetaSystem n) X (X.res i a) →
      Drops (Support.thetaSystem n) Y (Y.res i b) := by
  constructor
  · intro h g i hg hi l
    have t := (drops_iff _ hg).mp l
    obtain ⟨w,d,j,k,u,v⟩ := disk_drop hg (Nat.lt_of_le_of_lt (Nat.zero_le _) t)
    have e : Y.res i b = Y.res ((theta n).mul d ((theta n).mul j i)) b :=
      h ⟨g,i,hg,hi,l,w,d,j,k,u,v⟩
    apply (drops_iff _ hg).mpr
    rw [e,← Y.comp]
    exact drop (d := d) ⟨j,v⟩ (by omega) _
  intro h r
  obtain ⟨c,e⟩ := collapse_test ((drops_iff _ r.globe).mp (h r.i r.globe r.inert r.loss))
    r.globe (d := r.down) ⟨r.side,r.section_eq⟩ r.adjacent
  unfold identityOn
  rw [← Y.comp,← Y.comp,← e,Y.comp r.side,r.section_eq,Y.ident]

variable {p : (theta n).hom x y}

theorem equalizes (u : UniversalQuotient (Support.thetaSystem n) X p a) (hp : Split p)
    (r : Relation a) : (theta n).mul r.i p = (theta n).mul (identityOn a r) p := by
  have k := (GlobularTest.strict_iff).mpr (Strings.Representable.strict_yo y)
  exact (equations_iff a (Y := yo y) p).mpr
    ((u _ k p).mpr (unique hp (c := (theta n).unit y) ((theta n).right p))) r

abbrev span : MultispanShape.{0,0} := ⟨Relation a,Unit,fun _ => (),fun _ => ()⟩

def equations : MultispanIndex (span a) (Models n) where
  left r := (embedding n).obj r.g
  right _ := (embedding n).obj x
  fst r := (embedding n).map r.i
  snd r := (embedding n).map (identityOn a r)

def quotient (u : UniversalQuotient (Support.thetaSystem n) X p a) (hp : Split p) :
    Multicofork (equations a) :=
  Multicofork.ofπ _ ((embedding n).obj y) (fun _ => (embedding n).map p)
    (fun r => ((embedding n).map_comp r.i p).symm.trans
      ((congrArg (fun f : (theta n).hom r.g y => (embedding n).map f) (equalizes a u hp r)).trans
        ((embedding n).map_comp (identityOn a r) p)))

end CollapseQuotient
end
end WeakUnits.Geometry.Sites
