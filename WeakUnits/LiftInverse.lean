module
public import WeakUnits.PartialTrackLift

@[expose] public section

/-! # A homotopy inverse to a Kan fibration can be made a section -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace KanFibration
open Track
variable {p : Map X Y} {a b c : Map K Y} {s : Map Y X}

def Reaches (r : Map K X) (p : Map X Y) (a : Map K Y) :=
  ∃ l : Map K X, l.thenMap p = a ∧ Homotopic r l

theorem changeEnd (k : KanFibration p) (H : Map (slab K) Y) (i j : Fin 2)
    (e : ∀ {n} (x : K.obj n), H.app (x,const i n) = a.app x)
    (f : ∀ {n} (x : K.obj n), H.app (x,const j n) = b.app x)
    {r : Map K X} (w : Reaches r p a) : Reaches r p b := by
  obtain ⟨l,g,u⟩ := w
  obtain ⟨t,v,_,y⟩ := Track.relative (U := empty K) k l H i
    (fun x => (congrArg (fun z => Map.app z x) g).trans (e x).symm)
    (fun _ h => False.elim h)
  let step (d : Fin 2) : Map K X :=
    ⟨fun x => t.app (x,const d _),fun u x => t.natural u (x,const d _)⟩
  have s : Homotopic (step 0) (step 1) :=
    .step ⟨fun x z => t.app (x,z),fun m x z => t.natural m (x,z),fun _ => rfl,fun _ => rfl⟩
  refine ⟨step j,Map.ext fun x => (y x _).trans (f x),
    u.trans ((Homotopic.of_eq (show l = step i from (Map.ext v).symm)).trans ?_)⟩
  have q : i = j ∨ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  rcases q with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .refl _
  · exact s
  exact s.symm

theorem reaches (k : KanFibration p) {r : Map K X} (v : Homotopic a b) :
    Reaches r p a ↔ Reaches r p b := by
  induction v with
  | step H =>
    let t : Map (slab K) Y := ⟨fun x => H.run x.1 x.2,fun u x => H.natural u x.1 x.2⟩
    exact ⟨changeEnd k t 0 1 H.start H.finish,changeEnd k t 1 0 H.finish H.start⟩
  | symm _ e => exact e.symm
  | trans _ _ h g => exact h.trans g

theorem strict_section (k : KanFibration p) (e : HEquiv p) :
    ∃ s : Map Y X, (∀ {n} (y : Y.obj n), p.app (s.app y) = y) ∧
      Homotopic (p.thenMap s) (identity X) := by
  obtain ⟨r,l,w⟩ := e
  obtain ⟨s,h,t⟩ := (reaches k (r := r) w).mp ⟨r,rfl,.refl r⟩
  exact ⟨s,fun y => congrArg (fun z => Map.app z y) h,(t.symm.pre p).trans l⟩

end KanFibration
end WeakUnits.Pasting
