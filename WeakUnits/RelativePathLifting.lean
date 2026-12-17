module
public import WeakUnits.StationaryPaths

@[expose] public section

/-! # Lifting a stationary zigzag from either end in a slice -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B R : Simp}

namespace Over
variable {P Q T D : Over Z} {a : Hom P Q} {b : Hom Q T}

namespace Rel
variable {U : Sub P.space} {f g : Hom P Q} {p : Hom T Q}

theorem lift_step (k : KanFibration p.map) (H : Path f g) (c : H.Still U) (i j : Fin 2)
    {a b : Hom P Q} (start : ∀ {n} (x : P.space.obj n), H.run x (const i n) = a.map.app x)
    (stop : ∀ {n} (x : P.space.obj n), H.run x (const j n) = b.map.app x) :
    Crosses U p a b := by
  intro r er
  have e {n} (x : P.space.obj n) : p.map.app (r.map.app x) = H.run x (const i n) :=
    (congrArg (fun u : Hom P Q => u.map.app x) er).trans (start x).symm
  obtain ⟨l,h,z,m⟩ := Track.relative (U := U) k r.map H.slab i e (fun x u t =>
    (c x u t).trans ((c x u (const i _)).symm.trans (e x).symm))
  have down {n} (x : P.space.obj n) t : T.proj.app (l.app (x,t)) = P.proj.app x :=
    (p.base _).symm.trans ((congrArg Q.proj.app (m x t)).trans (H.fixed x t))
  let atEnd (d : Fin 2) : Hom P T :=
    ⟨⟨fun x => l.app (x,const d _),fun u x => l.natural u (x,const d _)⟩,fun x => down x _⟩
  have step : Zigzag (atEnd 0) (atEnd 1) :=
    .step ⟨⟨fun x t => l.app (x,t),fun u x t => l.natural u (x,t),fun _ => rfl,fun _ => rfl⟩,down⟩
  refine ⟨atEnd j,Hom.ext fun x => (m x _).trans (stop x),fun x w => z x w _,
    (Zigzag.of_eq (show r = atEnd i from (Hom.ext h).symm)).trans ?_⟩
  have e : i = j ∨ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  rcases e with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .refl _
  · exact step
  exact step.symm

theorem lifts (k : KanFibration p.map) (v : Rel U f g) :
    Crosses U p f g ∧ Crosses U p g f := by
  induction v with
  | step H c => exact ⟨lift_step k H c 0 1 H.start H.finish,lift_step k H c 1 0 H.finish H.start⟩
  | symm _ h => exact h.symm
  | trans _ _ h t => exact ⟨chain U p h.1 t.1,chain U p t.2 h.2⟩

end Rel

end Over
end WeakUnits.Pasting
