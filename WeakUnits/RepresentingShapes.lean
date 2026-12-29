module
public import WeakUnits.DenseTests

@[expose] public section

/-! # Realising the representables and factoring sections through the generic cell -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace Description
variable (D : Description V n)

def shape (x : (theta n).Obj) : V.Obj :=
  (D.presents _ (Strings.Representable.strict_yo x)).choose

def display (x : (theta n).Obj) : SetIso (yo x) (D.view (D.shape x)) :=
  Classical.choice (D.presents _ (Strings.Representable.strict_yo x)).choose_spec

def generic (x : (theta n).Obj) : (D.view (D.shape x)).obj x :=
  (D.display x).to.sectionAt

def read (f : V.Hom (D.shape x) X) : (D.view X).obj x :=
  (D.map f).app (D.generic x)

def factor (s : (D.view X).obj x) : V.Hom (D.shape x) X :=
  (D.full ((D.display x).inv.seq (yoneda _ s))).choose

theorem read_factor (s : (D.view X).obj x) : D.read (D.factor s) = s := by
  change (D.map (D.factor s)).app _ = _
  rw [show D.map (D.factor s) = (D.display x).inv.seq (yoneda _ s) from
    (D.full _).choose_spec]
  change (D.view X).res ((D.display x).inv.app ((D.display x).to.app ((theta n).unit x))) s = s
  exact (congrArg (fun f => (D.view X).res f s)
    ((D.display x).left ((theta n).unit x))).trans ((D.view X).ident s)

theorem read_inj {f g : V.Hom (D.shape x) X} (h : D.read f = D.read g) : f = g := by
  apply D.faithful
  refine NatMap.ext fun {y} t => ?_
  obtain ⟨u,rfl⟩ : ∃ u : (theta n).hom y x, (D.display x).to.app u = t :=
    ⟨(D.display x).inv.app t,(D.display x).right _⟩
  exact (((D.display x).to.seq (D.map f)).yoneda u).symm.trans
    ((congrArg ((D.view X).res u) h).trans (((D.display x).to.seq (D.map g)).yoneda u))

theorem factor_read (f : V.Hom (D.shape x) X) : D.factor (D.read f) = f :=
  D.read_inj (D.read_factor _)

theorem read_post (f : V.Hom (D.shape x) X) (g : V.Hom X Y) :
    D.read (V.mul f g) = (D.map g).app (D.read f) := D.comp f g _

def on (u : (theta n).hom x y) : V.Hom (D.shape x) (D.shape y) :=
  D.factor ((D.view _).res u (D.generic y))

theorem read_pre (u : (theta n).hom x y) (f : V.Hom (D.shape y) X) :
    D.read (V.mul (D.on u) f) = (D.view X).res u (D.read f) := by
  rw [D.read_post, on, D.read_factor, (D.map f).natural]; rfl

def tests : Tests V n where
  shape := D.shape
  on := D.on
  ident x := D.read_inj ((D.read_factor _).trans (((D.view _).ident _).trans (D.ident _).symm))
  comp f g := D.read_inj (by
    rw [D.read_pre]
    unfold on
    rw [D.read_factor, D.read_factor, (D.view _).comp])

end Description
end
end WeakUnits.StrictTower
