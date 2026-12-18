module
public import WeakUnits.ReductionCover

@[expose] public section

/-! # Rigidity and local unique lifting give a covering of the proper presentation orders -/
namespace WeakUnits.Theta
open Site
namespace Expansion

open Collapse
variable {n : Nat} {K L : SetPre (theta n)} {p : NatMap K L}
    {a b : (theta n).Obj} {r : K.obj (topGlobe n).obj}


namespace Reduced
open CutMaps (Thin)
variable (d : Reduced p)

variable (h : d.Up r) (u : Fibre.Rigid L (p.app r))
include u

include h in
theorem right (a b c : Obj K r) (l : a.val.Refines b.val) (k : a.val.Refines c.val)
    (t : d.send b.val = d.send c.val) : b = c := by
  rcases b with ⟨⟨x,b,o,m⟩,j⟩
  rcases c with ⟨⟨y,c,q,v⟩,i⟩
  have e : (⟨x,p.app b⟩ : Σ z, L.obj z) = ⟨y,p.app c⟩ :=
    congrArg (fun b => (⟨b.shape,b.label⟩ : Σ z, L.obj z)) t
  obtain ⟨rfl,z⟩ := Sigma.mk.inj e
  have r' := eq_of_heq z
  obtain ⟨f,g,w⟩ := l
  obtain ⟨f',g',w'⟩ := k
  let s : Obj K r := ⟨⟨x,b,o,m⟩,j⟩
  have r₁ : L.res f (p.app b) = p.app a.val.label := (p.natural _ _).symm.trans (congrArg _ w)
  have r₂ : L.res f' (p.app b) = p.app a.val.label :=
    (congrArg _ r').trans ((p.natural _ _).symm.trans (congrArg _ w'))
  cases u (d.send a.val) (d.send s.val) f f' g g' r₁ r₂
  have e' : b = c := (h a ((d.map r).app s) f ⟨g,r₁⟩).eq ⟨w,rfl⟩ ⟨w',r'.symm⟩
  subst c
  rfl

theorem left (a b c : Obj K r) (l : a.val.Refines c.val) (k : b.val.Refines c.val)
    (t : d.send a.val = d.send b.val) : a = b := by
  rcases a with ⟨⟨x,a,o,m⟩,j⟩
  rcases b with ⟨⟨y,b,q,v⟩,i⟩
  have e : (⟨x,p.app a⟩ : Σ z, L.obj z) = ⟨y,p.app b⟩ :=
    congrArg (fun b => (⟨b.shape,b.label⟩ : Σ z, L.obj z)) t
  obtain ⟨rfl,z⟩ := Sigma.mk.inj e
  obtain ⟨f,g,w⟩ := l
  obtain ⟨f',g',w'⟩ := k
  let s : Obj K r := ⟨⟨x,a,o,m⟩,j⟩
  have r₁ : L.res f (p.app c.val.label) = p.app a := (p.natural _ _).symm.trans (congrArg _ w)
  have r₂ : L.res f' (p.app c.val.label) = p.app a :=
    (p.natural _ _).symm.trans ((congrArg _ w').trans (eq_of_heq z).symm)
  cases u (d.send s.val) (d.send c.val) f f' g g' r₁ r₂
  have g : a = b := w.symm.trans w'
  subst b
  rfl

include h in
theorem covering : Join.Covering.Lifts (d.map r) :=
  ⟨d.up h,d.down,fun l k e => d.right h u _ _ _ l k (congrArg Subtype.val e),
    fun l k e => d.left u _ _ _ l k (congrArg Subtype.val e)⟩
end Reduced
end Expansion
end WeakUnits.Theta
