module
public import WeakUnits.MatchingFlags
public import WeakUnits.PartitionDiagram

@[expose] public section

/-! # Block labels of the actual columns and the formula for their top maps -/

namespace WeakUnits.Cutting.Assembly
open CutMaps Join Words Interval Pasting Theta.Support
noncomputable section
variable {C G : Type} {M : Model G C} {K : Book M} {a : C} {B : Thin}
    {S : Allocation B} (U : Assembly K a S) {A : Category C} (H : Attached K A)
    {b c : B.Obj} (p : U.Entries A b) (q : U.Entries A c) (e : B.le b c)

abbrev Partitions := Cutting.Partitions.total U.slots (K.R a) (K.listed a)
abbrev identify := Cutting.Partitions.totalIso U.slots (K.R a) (K.listed a)

def blocks : (Cutting.Partitions.fibre U.slots (K.R a) b).Obj :=
  fun i => (U.scale H p i).partition

theorem blocks_size (i) : (U.blocks H p i).size = (p i).n := rfl

theorem blocks_at (i) (k) (hk : k ≤ (p i).n) (x : K.E (U.cell b i)) :
    ((p i).pair H k hk).mark x = true ↔
      ((U.blocks H p i).block ⟨(U.frame b i).name x, ⟨trivial,x,rfl⟩⟩).val < k := by
  rw [(p i).marked H (U.frame b i)]
  exact (U.scale H p i).rank_spec ⟨(U.frame b i).name x, ⟨trivial,x,rfl⟩⟩ k hk

def partitioned (p : U.Decorated (A := A)) : U.Partitions.Obj :=
  ⟨p.1,U.blocks H p.2⟩

theorem read_partitioned (p : U.Decorated (A := A)) :
    U.identify.to (U.partitioned H p) = U.pack H p :=
  congrArg (Sigma.mk p.1) (funext fun i => (U.scale H p.2 i).recovers)

theorem unpack_partitioned (p : U.Decorated (A := A)) :
    U.identify.symm.to (U.pack H p) = U.partitioned H p :=
  U.identify.inj ((U.identify.right (U.pack H p)).trans (U.read_partitioned H p).symm)

def Counts (f : U.Arrows p q e) := ∀ i j (u : S.hit e i j),
  (U.blocks H p i).Counts (U.blocks H q j) (inside u) (f i j u)

theorem counts_tracks {f : U.Arrows p q e} :
    U.Counts H p q e f ↔ U.Tracks H p q e f := by
  unfold Counts Tracks
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun u => ?_
  erw [Ranked.counts_iff]
  unfold Scale.Tracks
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  change (U.scale H q j).partition.initial ((f i j u).atV k hk) =
    Levels.mask _ ((U.scale H p i).partition.initial k) ↔ _
  erw [(U.scale H q j).read_back _ ((f i j u).bound k hk),(U.scale H p i).read_back k hk]
  rfl

theorem allows_counts :
    U.Allows H p q e ↔ ∃ f : U.Arrows p q e, U.Active p q e f ∧ U.Counts H p q e f ∧
      ∀ g : U.Arrows p q e, U.Counts H p q e g → g = f := by
  constructor
  · intro h
    obtain ⟨f,l,u⟩ := h.arrows
    exact ⟨f,l,(U.counts_tracks H p q e).mpr u,fun g v =>
      ((U.counts_tracks H p q e).mp v).unique u⟩
  rintro ⟨f,_,h,_⟩
  exact ((U.counts_tracks H p q e).mp h).allows

end
end WeakUnits.Cutting.Assembly
