module
public import WeakUnits.SitePull

@[expose] public section

/-! # Transporting the generator and Segal core tests along isomorphisms -/
namespace WeakUnits.Theta.Site
variable {C D : Cat} {X Y Z K L : SetPre C}
    {A B : Part X} {F G : Part Y}

structure SetIso (X Y : SetPre C) where
  to : NatMap X Y
  inv : NatMap Y X
  left : ∀ {x} (s : X.obj x), inv.app (to.app s) = s
  right : ∀ {x} (s : Y.obj x), to.app (inv.app s) = s

namespace SetIso
variable (e : SetIso X Y)

def symm : SetIso Y X := ⟨e.inv,e.to,e.right,e.left⟩
def refl (X : SetPre C) : SetIso X X :=
  let i : NatMap X X := ⟨id,fun _ _ => rfl⟩
  ⟨i,i,fun _ => rfl,fun _ => rfl⟩

def trans (f : SetIso Y Z) : SetIso X Z where
  to := e.to.seq f.to
  inv := f.inv.seq e.inv
  left s := (congrArg e.inv.app (f.left _)).trans (e.left s)
  right s := (congrArg f.to.app (e.right _)).trans (f.right s)

def pull (H : Fun D C) : SetIso (X.pull H) (Y.pull H) :=
  ⟨e.to.pull H,e.inv.pull H,fun _ => e.left _,fun _ => e.right _⟩

def Takes (A : Part X) (F : Part Y) := ∀ {x} (s : X.obj x), A.has s ↔ F.has (e.to.app s)

theorem takes_full : e.Takes (full X) (full Y) := fun _ => Iff.rfl

theorem Takes.reverse {e : SetIso X Y} (u : e.Takes A F) : e.symm.Takes F A := by
  intro x s
  exact (Iff.of_eq (congrArg F.has (e.right s).symm)).trans (u _).symm

def back (h : e.Takes A F) (p : Label F K) : Label A K where
  val s u := p.val _ ((h s).mp u)
  natural f s _ := (p.congr _ _ (e.to.natural f s)).trans (p.natural f _ _)

theorem retr (h : e.Takes A F) (p : Label A K) :
    e.back h (e.symm.back h.reverse p) = p :=
  Label.ext fun _ _ => p.congr _ _ (e.left _)

theorem exact {T : Pre C} (h : e.Takes A F) (k : e.Takes B G) (t : Exact T F G) :
    Exact T A B := by
  obtain ⟨l,v⟩ := t
  refine ⟨fun s u => (k s).mpr (l _ ((h s).mp u)),?_⟩
  intro W U V i a b r
  obtain ⟨w,m,n⟩ := v i (e.symm.back h.reverse a) (e.symm.back k.reverse b)
    (congrArg (e.symm.back h.reverse) r)
  exact ⟨e.back k w,(congrArg (e.back h) m).trans (e.retr h a),
    (congrArg (e.back k) n).trans (e.retr k b)⟩

end SetIso
end WeakUnits.Theta.Site

namespace WeakUnits.Theta.Reduction
open Site
variable {C D : Cat} (H : Reduction C D)

def representable (x : D.Obj) :
    SetIso ((yo (C := D) x).pull H.r) (yo (H.i.obj x)) where
  to := ⟨H.toHigher,fun f g => by
    change H.toHigher (D.mul (H.r.map f) g) = C.mul f (H.toHigher g)
    erw [← H.higher (C.mul _ _),H.source,H.lower]⟩
  inv := ⟨H.toLower,fun f g => H.source f g⟩
  left := H.lower
  right := H.higher

end WeakUnits.Theta.Reduction
