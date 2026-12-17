module
public import WeakUnits.Allocation

@[expose] public section

/-! # Reading a flag refinement as active maps in the top ordinals -/
namespace WeakUnits.Cutting.Assembly
open CutMaps Join Words Interval Pasting Theta.Support
variable {C G : Type} {M : Model G C} {K : Book M} {a : C} {B : Thin}
   {S : Allocation B} (U : Assembly K a S) {A : Category C} (H : Attached K A)
   {b c : B.Obj} (p : U.Entries A b) (q : U.Entries A c) (e : B.le b c)

abbrev Arrows := ∀ i j, S.hit e i j → Arrow (p i).n (q j).n

def Active (f : U.Arrows p q e) := ∀ i j h, Ordinal.Active (f i j h)

noncomputable def scale (i : S.J b) : Scale (U.flags H p i) (p i).n := (p i).scale H (U.frame b i)

def Tracks (f : U.Arrows p q e) := ∀ i j h,
  Scale.Tracks (U.scale H p i) (U.scale H q j) (f i j h)

def Allows : Prop :=
  (U.slots.fibre (K.R a) c).le ((U.slots.refineMap (K.R a) e).app (U.flags H p)) (U.flags H q)

variable {U H p q e}

theorem inside {i j} (h : S.hit e i j) (x) :
    (U.whole c).occ j x → (U.whole b).occ i x := by
  obtain rfl := S.above h
  exact U.slots.incl e j x

theorem Tracks.active {f : U.Arrows p q e} (h : U.Tracks H p q e f) :
    U.Active p q e f := fun i j u => (h i j u).active (inside u)

theorem Tracks.unique {f g : U.Arrows p q e} (h : U.Tracks H p q e f) (k : U.Tracks H p q e g) :
    f = g :=
  funext fun i => funext fun j => funext fun u => (h i j u).unique (k i j u)

theorem Tracks.allows {f : U.Arrows p q e} (h : U.Tracks H p q e f) : U.Allows H p q e :=
  fun j => (h _ _ (S.covers e j)).restrict (inside (S.covers e j))

theorem Allows.arrows (h : U.Allows H p q e) :
    ∃ f : U.Arrows p q e, U.Active p q e f ∧ U.Tracks H p q e f := by
  have r (i j) (u : S.hit e i j) : ∃ f, Scale.Tracks (U.scale H p i) (U.scale H q j) f := by
    have k := (Scale.ordinal (U.scale H p i) (U.scale H q j) (inside u)).mp (by
      obtain rfl := S.above u; exact h j)
    exact ⟨_,k.choose_spec.2.1⟩
  let f : U.Arrows p q e := fun i j u => (r i j u).choose
  have k : U.Tracks H p q e f := fun i j u => (r i j u).choose_spec
  exact ⟨f,k.active,k⟩

theorem tracks_iff {f : U.Arrows p q e} :
    U.Tracks H p q e f ↔
      ∀ i j (u : S.hit e i j) k hk x, ((p i).pair H k hk).mark ((U.piece e i).name j u x) =
        ((q j).pair H _ ((f i j u).bound k hk)).mark x := by
  unfold Tracks
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro u
  rw [tracks_on (U.frame c j)]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  apply forall_congr'
  intro x
  rw [(p i).marked H (U.frame b i),(q j).marked H (U.frame c j)]
  unfold scale frame
  simp only [Book.Regions.frame,U.coherent e i j u]

end WeakUnits.Cutting.Assembly
