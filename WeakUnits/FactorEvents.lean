module
public import WeakUnits.FactorChanges

@[expose] public section

/-! # Event diagrams classify lists of factors -/
namespace WeakUnits.Words
open Orders Factorizations

variable {G C E : Type} {M : Model G C} {a : C}

/-- Data at the level of individual adjacent swaps. Both directions
record the position of the swap. -/
structure Events (M : Model G C) (a : C) (E : Type) where
  base : List E
  nodup : base.Nodup
  all : ∀ i, i ∈ base
  rel : E → E → Prop
  irr : ∀ i, ¬ rel i i
  trans : ∀ i j k, rel i j → rel j k → rel i k
  start : Extends rel base
  run : List E → List G → Prop
  schedule : ∀ {s}, base.Perm s → Extends rel s → ∃ l, run s l
  valid : ∀ {l}, M.presents a l ↔ ∃ s, run s l
  orders : ∀ {s l}, run s l → base.Perm s ∧ Extends rel s
  size : ∀ {s l}, run s l → s.length = l.length
  named : ∀ {s t l}, run s l → run t l → s = t
  actual : ∀ {s l k}, run s l → run s k → l = k
  lift : ∀ {s l k n}, run s l → Adjacent M.rule n l k →
    ∃ p q i j, s = p ++ i::j::q ∧ n = p.length + 1 ∧ run (p ++ j::i::q) k
  exchange : ∀ {p q i j l}, run (p ++ i::j::q) l → ¬ rel i j → ¬ rel j i →
    ∃ k, run (p ++ j::i::q) k ∧ Adjacent M.rule (p.length+1) l k

namespace Events
variable (D : Events M a E) {s t : List E} {l k : List G} {K L : List Nat}
  {p q : List C} {U V : List (E → Bool)}

theorem full (h : D.run s l) (e : E) : e ∈ s := (D.orders h).1.mem_iff.mp (D.all e)
theorem distinct (h : D.run s l) : s.Nodup := (D.orders h).1.nodup D.nodup
theorem perm (h : D.run s l) (g : D.run t k) : s.Perm t :=
  (D.orders h).1.symm.trans (D.orders g).1

variable [DecidableEq E]

theorem invariant (h : D.run s l) (g : Locked M.rule K l k) :
    ∃ t, D.run t k ∧ ideals s K = ideals t K := by
  induction g generalizing s with
  | refl => exact ⟨_,h,rfl⟩
  | one m f =>
    obtain ⟨p,q,i,j,rfl,rfl,t⟩ := D.lift h m
    exact ⟨_,t,List.map_congr_left (fun _ u => untouched p q i j _ (fun e => f (e ▸ u)))⟩
  | trans _ _ ih jh =>
    obtain ⟨_,b,r⟩ := ih h
    obtain ⟨_,c,u⟩ := jh b
    exact ⟨_,c,r.trans u⟩

theorem realize_route (h : D.run s l) (mark : ideals s K = U)
    (r : Route (WithCuts D.rel U) s t) : ∃ k, D.run t k ∧ Locked M.rule K l k := by
  induction r generalizing l with
  | refl => exact ⟨_,h,.refl _⟩
  | swap p q i j a b =>
    obtain ⟨u,v,e⟩ := layer_swap_iff.mp ⟨a,b⟩
    obtain ⟨k,t,m⟩ := D.exchange h u v
    refine ⟨k,t,.one m ?_⟩
    intro g
    apply cut_separates (D.distinct h)
    exact e _ (mark ▸ List.mem_map.mpr ⟨_,g,rfl⟩)
  | trans _ _ ih jh =>
    obtain ⟨_,b,r⟩ := ih h mark
    obtain ⟨_,b',v⟩ := D.invariant h r
    obtain rfl := D.named b b'
    obtain ⟨_,c,u⟩ := jh b (v.symm.trans mark)
    exact ⟨_,c,r.trans u⟩

theorem locked (h : D.run s l) (g : D.run t k) :
    Locked M.rule K l k ↔ ideals s K = ideals t K := by
  constructor
  · intro f
    obtain ⟨_,t,r⟩ := D.invariant h f
    exact D.named t g ▸ r
  intro e
  have cuts (s : List E) (nd : s.Nodup) : ∀ v ∈ ideals s K, Cut v s := by
    intro v m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact initial_cut nd i
  have r := connected_relative _ (D.orders h).2 (D.orders g).2 (D.perm h g)
    (cuts s (D.distinct h)) (by rw [e]; exact cuts t (D.distinct g))
  obtain ⟨_,q,z⟩ := D.realize_route h rfl r
  exact D.actual q g ▸ z

theorem recover (h : D.run s l) (b : Blocks M l K p) :
    (ideals s K).map (fun v => (D.base.filter v).length) = K := by
  unfold ideals
  rw [List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro i m
  have v := (b.positions.2 i m).2
  rw [← D.size h] at v
  exact ((D.orders h).1.filter _).length_eq.trans (count_initial (D.distinct h) (Nat.le_of_lt v))

theorem classify (h : D.run s l) (g : D.run t k) (b : Blocks M l K p) (c : Blocks M k L q) :
    p = q ↔ ideals s K = ideals t L := by
  rw [b.equality c,D.locked h g]
  constructor
  · rintro ⟨rfl,e⟩; exact e
  intro e
  have m := congrArg (List.map fun v => (D.base.filter v).length) e
  rw [D.recover h b,D.recover g c] at m
  subst L
  exact ⟨rfl,e⟩

end Events
end WeakUnits.Words
