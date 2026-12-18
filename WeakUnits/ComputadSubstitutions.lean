module
public import WeakUnits.VolumeSubstitution

@[expose] public section

/-! # Extensionality, identity and composition of maps on the three free stages -/
namespace WeakUnits.Theta
open Site
namespace NerveStep
open Cellular
variable {n : Nat} {K L H K' L' H' : SetPre (theta n)} {I J J' : Type} {w z : (theta n).Obj}
    {s : NerveStep L H J w} {s' : NerveStep L' H' J' w}
    {d : GlobeFaces (Support.thetaSystem n) z w} {P : Shapes (theta n) I}
    {a : NatMap L K} {b : J → K.obj w} {a' : NatMap L' K'} {b' : J' → K'.obj w}
    {g : s.Fits d a b} {g' : s'.Fits d a' b'}
    {R : Layers s.domain P} {Q : Layers s'.domain P} {U : Fillers P K} {V : Fillers P K'}
    {f : NatMap H H'} {u : NatMap K K'}

theorem Subst.sides {l : NatMap L L'} {j : J → J'} (a : s.Subst s' l j f)
    (d : GlobeFaces (Support.thetaSystem n) z w) (i : J) (e : Bool) :
    l.app (s.side d i e) = s'.side d (j i) e := by
  apply s'.inc_inj
  rw [← a.lower_map,← s.on_generator,f.natural,a.top,s'.on_generator]

end NerveStep
end WeakUnits.Theta

namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval NerveStep
variable {P P' P'' : Rules} {Z : Three P} {Z' : Three P'} {Z'' : Three P''}
    {C : Computad Z} {D : Computad Z'} {E : Computad Z''}
noncomputable section

open Enriched Boundary Theta.Strings Theta.Collapse.Wreath

namespace Map₁

def ident (C : Computad Z) : Map₁ C C :=
  ⟨id,id,reflMap _,Subst.refl _⟩

def seq (m : Map₁ C D) (k : Map₁ D E) : Map₁ C E :=
  ⟨k.obj ∘ m.obj,k.edge ∘ m.edge,m.path.seq k.path,m.subst.seq k.subst⟩

theorem ext {m k : Map₁ C D} (e : m.obj = k.obj) (v : m.edge = k.edge) : m = k := by
  rcases m with ⟨l,j,p,h⟩
  rcases k with ⟨l',j',p',h'⟩
  change l = l' at e
  change j = j' at v
  subst l' j'
  have x : p = p' := h.unique h' (C.pathStep.free D.pathGeometry.strict)
  cases x
  rfl

end Map₁

namespace Map₂

def ident (C : Computad Z) : Map₂ C C :=
  ⟨.ident C,id,reflMap _,Subst.refl _⟩

def seq (m : Map₂ C D) (k : Map₂ D E) : Map₂ C E :=
  ⟨m.toMap₁.seq k.toMap₁,k.box ∘ m.box,m.panel.seq k.panel,m.boxes.seq k.boxes⟩

theorem ext {m k : Map₂ C D} (e : m.toMap₁ = k.toMap₁) (v : m.box = k.box) : m = k := by
  rcases m with ⟨l,j,p,h⟩
  rcases k with ⟨l',j',p',h'⟩
  change l = l' at e
  change j = j' at v
  subst l' j'
  have x : p = p' := h.unique h' (C.planeStep.free D.planeGeometry.strict)
  cases x
  rfl

end Map₂

namespace Map₃

def ident (C : Computad Z) : Map₃ C C :=
  ⟨.ident C,id,reflMap _,Subst.refl _⟩

def seq (m : Map₃ C D) (k : Map₃ D E) : Map₃ C E :=
  ⟨m.toMap₂.seq k.toMap₂,k.cube ∘ m.cube,m.volume.seq k.volume,m.cubes.seq k.cubes⟩

theorem ext {m k : Map₃ C D} (e : m.toMap₂ = k.toMap₂) (v : m.cube = k.cube) : m = k := by
  rcases m with ⟨l,j,p,h⟩
  rcases k with ⟨l',j',p',h'⟩
  change l = l' at e
  change j = j' at v
  subst l' j'
  have x : p = p' := h.unique h' (C.spaceStep.free D.spaceGeometry.strict)
  cases x
  rfl

end Map₃
end
end WeakUnits.Rewriting.Computad
