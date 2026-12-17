module
public import WeakUnits.FactorFlags

@[expose] public section

/-! # Changing from local occurrence names to the support of a slot -/
namespace WeakUnits.Cutting
open Join Orders
variable {E X : Type} {r : E → E → Prop} {R : X → X → Prop} {P : X → Prop}

structure Frame (r : E → E → Prop) (R : X → X → Prop) (P : X → Prop) where
  name : E → X
  inj : Function.Injective name
  range : ∀ x, P x ↔ ∃ i, name i = x
  order : ∀ i j, R (name i) (name j) ↔ r i j

namespace Frame
variable (f : Frame r R P)

def self (r : E → E → Prop) : Frame r r (fun _ => True) :=
  ⟨id,fun _ _ => id,fun x => ⟨fun _ => ⟨x,rfl⟩,fun _ => trivial⟩,fun _ _ => Iff.rfl⟩

theorem mem (i) : P (f.name i) := (f.range _).mpr ⟨i,rfl⟩

noncomputable def send (p : E → Bool) (x : X) : Bool := by
  classical
  exact decide (∃ i, f.name i = x ∧ p i = true)

theorem sent {p : E → Bool} {x : X} :
    f.send p x = true ↔ ∃ i, f.name i = x ∧ p i = true := by simp [send]

theorem back (p : E → Bool) (i) : f.send p (f.name i) = p i := by
  apply Bool.eq_iff_iff.mpr
  rw [sent]
  constructor
  · rintro ⟨j,e,h⟩
    exact f.inj e ▸ h
  exact fun t => ⟨i,rfl,t⟩

theorem supp {p : E → Bool} (x) (h : f.send p x = true) : P x := by
  obtain ⟨i,e,_⟩ := f.sent.mp h
  exact (f.range x).mpr ⟨i,e⟩

theorem recover (p : X → Bool) (h : ∀ x, p x = true → P x) :
    f.send (p ∘ f.name) = p := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [sent]
  constructor
  · rintro ⟨i,rfl,e⟩
    exact e
  intro e
  obtain ⟨i,rfl⟩ := (f.range _).mp (h x e)
  exact ⟨i,rfl,e⟩

theorem included {p q : E → Bool} :
    Included (f.send p) (f.send q) ↔ Included p q := by
  constructor
  · intro t x
    simpa only [back] using t (f.name x)
  intro t x h
  obtain ⟨i,rfl,e⟩ := f.sent.mp h
  exact f.sent.mpr ⟨i,rfl,t _ e⟩

theorem faithful {p q : E → Bool} : f.send p = f.send q ↔ p = q := by
  refine ⟨fun e => funext fun i => ?_,congrArg f.send⟩
  rw [← f.back p i,e,f.back]

noncomputable def push (F : Flags r) : Levels R P where
  has t := ∃ p, F.has p ∧ f.send p = t
  across := by
    rintro _ ⟨p,e,rfl⟩
    obtain ⟨⟨x,_,b⟩,⟨y,_,c⟩⟩ := F.across e
    exact ⟨⟨_,f.mem x,(f.back _ _).trans b⟩,⟨_,f.mem y,(f.back _ _).trans c⟩⟩
  support := by rintro _ ⟨_,_,rfl⟩; exact f.supp
  ideal := by
    rintro _ ⟨p,h,rfl⟩ x y hx e hy
    obtain ⟨i,rfl⟩ := (f.range _).mp hx
    obtain ⟨j,rfl,v⟩ := f.sent.mp hy
    exact (f.back _ _).trans (F.ideal h i j trivial ((f.order _ _).mp e) v)
  chain := by
    rintro _ _ ⟨_,h,rfl⟩ ⟨_,g,rfl⟩
    exact (F.chain h g).imp f.included.mpr f.included.mpr

def pull (F : Levels R P) : Flags r where
  has p := ∃ t, F.has t ∧ t ∘ f.name = p
  across := by
    rintro _ ⟨p,e,rfl⟩
    obtain ⟨⟨x,a,b⟩,⟨y,d,c⟩⟩ := F.across e
    obtain ⟨i,rfl⟩ := (f.range _).mp a
    obtain ⟨j,rfl⟩ := (f.range _).mp d
    exact ⟨⟨i,trivial,b⟩,⟨j,trivial,c⟩⟩
  support _ _ _ := trivial
  ideal := by
    rintro _ ⟨_,h,rfl⟩ x y _ e
    exact F.ideal h _ _ (f.mem x) ((f.order _ _).mpr e)
  chain := by
    rintro _ _ ⟨_,h,rfl⟩ ⟨_,g,rfl⟩
    exact (F.chain h g).imp (fun v i => v (f.name i)) (fun v i => v (f.name i))

theorem pull_push (F : Flags r) : f.pull (f.push F) = F := by
  apply Levels.ext
  have e (p) : f.send p ∘ f.name = p := funext (f.back p)
  intro p
  constructor
  · rintro ⟨_,⟨t,h,rfl⟩,rfl⟩
    rwa [e]
  exact fun h => ⟨_,⟨p,h,rfl⟩,e p⟩

theorem push_pull (F : Levels R P) : f.push (f.pull F) = F := by
  apply Levels.ext
  intro p
  constructor
  · rintro ⟨_,⟨t,h,rfl⟩,rfl⟩
    rwa [f.recover _ (F.support h)]
  exact fun h => ⟨_,⟨p,h,rfl⟩,f.recover _ (F.support h)⟩

end Frame
end WeakUnits.Cutting
