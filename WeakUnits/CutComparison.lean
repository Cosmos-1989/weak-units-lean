module
public import WeakUnits.IntervalRanks
public import WeakUnits.RegionAssembly

@[expose] public section

/-! # Comparing the ordinal maps with equality of interval labels -/
namespace WeakUnits.Cutting
open Join Pasting Orders
variable {X E : Type} {R : X → X → Prop} {P : X → Prop}
    {r : E → E → Prop} {F : Levels R P} {n m : Nat}

def Frame.pullScale (f : Frame r R P) (z : Scale F n) : Scale (f.pull F) n where
  cut i hi := z.cut i hi ∘ f.name
  first := by rw [z.first]; rfl
  last := funext fun x => by
    rw [z.last]
    exact (total_iff.mpr (f.mem x)).trans (total_iff.mpr trivial).symm
  order i j hi hj := by
    rw [← z.order i j hi hj]
    constructor
    · intro h x a
      obtain ⟨w,rfl⟩ := (f.range x).mp (z.bound i hi x a)
      exact h w a
    exact fun h u => h _
  inner p := by
    constructor
    · rintro ⟨t,h,rfl⟩
      obtain ⟨_,u,v,rfl⟩ := (z.inner t).mp h
      exact ⟨_,u,v,rfl⟩
    rintro ⟨_,t,v,rfl⟩
    exact ⟨_,(z.inner _).mpr ⟨_,t,v,rfl⟩,rfl⟩

theorem tracks_on {Q G} (f : Frame r R Q) (z : Scale F n) (y : Scale G m)
    (g : Arrow n m) :
    @Scale.Tracks X R P Q F G n m z y g ↔
      ∀ i hi x, z.cut i hi (f.name x) = y.cut _ (g.bound i hi) (f.name x) := by
  constructor
  · intro t i hi x
    rw [t]
    apply Bool.eq_iff_iff.mpr
    rw [Levels.mark]
    exact ⟨fun u => ⟨f.mem _,u⟩,And.right⟩
  intro t i hi
  apply Scale.mask_eq (y.bound _ _)
  intro v h
  obtain ⟨x,rfl⟩ := (f.range _).mp h
  exact t _ _ _

end WeakUnits.Cutting

namespace WeakUnits.Interval.Chain
open Cutting Cutting.Book Join Words Pasting Theta.Support
variable {G C J X : Type} {M : Model G C} {K : Book M} {A : Category C} {a : C}
    {n m : Nat} {p : Chain A n} {q : Chain A m} (H : Attached K A)

theorem split_res {g : Arrow n m} (u : Ordinal.Active g) (h : q.total = a)
    (i) (hi : i ≤ n) :
    split H ((q.res_active u).trans h) i hi = split H h _ (g.bound i hi) :=
  Pair.ext (q.congr u.1 rfl) (q.congr rfl u.2)

variable {P Q : X → Prop} {R : X → X → Prop} {F : Levels R P} {V : Levels R Q}
    {b : C} {g : Arrow n m}

theorem slot_track (α : Frame (K.R a) R P) (β : Frame (K.R b) R Q)
    (s : K.E b → K.E a) (e : ∀ x, β.name x = α.name (s x))
    (h : p.total = a) (k : q.total = b) (v : p.Positive) (w : q.Positive)
    (t : Records K.top (K.D a) p.edges (α.pull F))
    (u : Records K.top (K.D b) q.edges (β.pull V))
    (z : Scale F n) (y : Scale V m) (active : Ordinal.Active g) :
    Scale.Tracks z y g ↔
      ∀ i hi x, (split H h i hi).mark (s x) =
        (split H ((q.res_active active).trans k) i hi).mark x := by
  rw [tracks_on β]
  simp only [split_res H active k,computed H h v t (α.pullScale z),computed H k w u (β.pullScale y)]
  simp only [Frame.pullScale,Function.comp_apply,e]

variable {b : J → C} {prod : (J → C) → C} {r : Chain A n}

theorem compare (U : K.Regions a b (fun _ => True) prod) (h : p.total = a)
    (k : r.total = a) (v : p.Positive) (q : J → Chain A n) (u : ∀ j, (q j).total = b j)
    (parts : ∀ i j l t, r.part i j l t = prod (fun z => (q z).part i j l t)) :
    p = r ↔ ∀ j i hi x, (split H h i hi).mark (U.name j trivial x) =
      (split H (u j) i hi).mark x := by
  have f (i hi j x) : (split H k i hi).mark (U.name j trivial x) =
      (split H (u j) i hi).mark x := by
    let t : K.Samples b := fun z => split H (u z) i hi
    have same : split H k i hi = U.join t := Pair.ext (parts _ _ _ _) (parts _ _ _ _)
    rw [same]
    exact U.mark t j trivial x
  constructor
  · rintro rfl
    exact fun j i hi => f i hi j
  intro t
  apply eq_by_marks H h k v
  intro i hi
  funext e
  obtain ⟨j,_,x,rfl⟩ := U.full e
  exact (t j i hi x).trans (f i hi j x).symm

end WeakUnits.Interval.Chain
