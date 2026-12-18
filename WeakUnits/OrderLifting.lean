module
public import WeakUnits.RefinementCovering

@[expose] public section

/-! # No ambiguity of a reduced presentation above a fixed total arrow -/
namespace WeakUnits.Theta
open Site
namespace Expansion

open Collapse
variable {n : Nat} {K L : SetPre (theta n)} {p : NatMap K L}
    {a b : (theta n).Obj} {r : K.obj (topGlobe n).obj}


namespace Reduced
open CutMaps (Thin)
variable (d : Reduced p)

structure Orders (d : Reduced p) (r : K.obj (topGlobe n).obj) : Prop where
  inj : Function.Injective (d.map r).app
  onto : Function.Surjective (d.map r).app

theorem orders (h : d.Up r) (u : Fibre.Rigid L (p.app r))
    (k : Join.Conical (Fibre.proper K r)) (l : Join.Conical (Fibre.proper L (p.app r))) :
    d.Orders r :=
  let a := (d.covering h u).bijective k l
  ⟨a.1,a.2⟩

theorem proper_lifts (h : d.Orders r) {s : L.obj a}
    (nd : Nondegenerate (Support.thetaSystem n) L s)
    (v : total (X := L) s = p.app r) (l : ¬ (Support.thetaSystem n).globe a) :
    Lifts p ((topGlobe n).arrow a) r s := by
  obtain ⟨⟨⟨x,t,k,m⟩,w⟩,e⟩ := h.onto ⟨⟨a,s,nd,v⟩,l⟩
  have j : (⟨x,p.app t⟩ : Σ z, L.obj z) = ⟨a,s⟩ :=
    congrArg (fun b : Obj L _ => (⟨b.val.shape,b.val.label⟩ : Σ z, L.obj z)) e
  obtain ⟨rfl,z⟩ := Sigma.mk.inj j
  cases eq_of_heq z
  refine ⟨t,⟨m,rfl⟩,?_⟩
  intro b q
  have k' : Nondegenerate (Support.thetaSystem n) K b :=
    reflects (p := p) (q.2.symm ▸ nd)
  let t₁ : Obj K r := ⟨⟨_,b,k',q.1⟩,l⟩
  let t₂ : Obj K r := ⟨⟨_,t,k,m⟩,w⟩
  have eq : t₁ = t₂ := h.inj (Subtype.ext (Fibre.ext (congrArg (Sigma.mk _) q.2)))
  exact eq_of_heq (Sigma.mk.inj (show (⟨x,b⟩ : Σ z, K.obj z) = ⟨x,t⟩ from
    congrArg (fun c : Obj K _ => (⟨c.val.shape,c.val.label⟩ : Σ z, K.obj z)) eq)).2

theorem onTotal (h : d.Orders r) (k : Nondegenerate (Support.thetaSystem n) K r) :
    OnTotal p r := by
  apply total_lift d
  intro z s nd v
  by_cases g : (Support.thetaSystem n).globe z
  · obtain ⟨rfl,e⟩ := total_globe g (topGlobe n).globe nd (d _ k)
      (v.trans (total_self (N := L) _).symm)
    cases eq_of_heq e
    exact ⟨_,⟨total_self (N := K) _,rfl⟩,fun a t => (total_self (N := K) a).symm.trans t.1⟩
  exact d.proper_lifts h nd v g
end Reduced
end Expansion
end WeakUnits.Theta
