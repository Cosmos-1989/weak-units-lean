module
public import WeakUnits.BarGenerators

@[expose] public section

/-! # Interchange of each lower composition with the top one -/
namespace WeakUnits.Rewriting
open Marked Cube
variable {P : Rules} {Z : Three P} {I J : Type} {d : Axis}
    {x x' y y' : Cell P} {a b c f : Cell3 Z}

namespace Axis

theorem commute {l k : Steps3 Z} (e : d.Fits x y) (r : Run3 x l x') (s : Run3 y k y') :
    Exchange3 (d.L.carry y l ++ d.R.carry x' k) (d.R.carry x k ++ d.L.carry y' l) := by
  have u := Weave.reverse_order (p := number l) (q := number k) (x' := x') (y' := y')
    e (by rw [plain_number]; exact r) (by rw [plain_number]; exact s)
  simpa only [plain_packed,steps,plain_append,Slot.plain_named,plain_number] using u.forget

theorem interchange_paths (p q r s : Path3 Z) (pq : p.dst = q.src) (rs : r.dst = s.src)
    (h : d.Fits p.src r.src) (k : d.Fits q.src s.src)
    (u : d.Fits (p.seq q pq).src (r.seq s rs).src)
    (v : (d.path3 p r h).dst = (d.path3 q s k).src) :
    (d.path3 (p.seq q pq) (r.seq s rs) u).agree ((d.path3 p r h).seq (d.path3 q s k) v) := by
  refine ⟨rfl,?_⟩
  have g : d.Fits q.src r.src := pq ▸ h.replace p.runs.parallel (.refl _)
  have e := commute g q.runs r.runs
  have a := (e.suffix (d.R.carry q.dst s.steps)).after (d.L.carry r.src p.steps)
  simp only [path3,Path3.seq,steps,Slot.carry,List.map_append,List.append_assoc,pq,rs] at a ⊢
  exact a

theorem Fits.both (e : d.Fits a.src b.src) : d.Fits a.dst b.dst :=
  e.replace a.parallel b.parallel

theorem interchange (h : d.Fits a.src c.src) (p : a.dst = b.src) (q : c.dst = f.src) :
    d.lower (a.seq b) (c.seq f) = (d.lower a c).seq (d.lower b f) := by
  have k : d.Fits b.src f.src := by rw [← p,← q]; exact h.both
  have m : (d.lower a c).dst = (d.lower b f).src := by
    rw [dst_lower h,src_lower k,p,q]
  obtain ⟨u,rfl⟩ := a.rep
  obtain ⟨v,rfl⟩ := b.rep
  obtain ⟨w,rfl⟩ := c.rep
  obtain ⟨t,rfl⟩ := f.rep
  rw [lower_mk _ _ _ h,lower_mk _ _ _ k] at m
  rw [Cell3.seq_mk _ _ p,Cell3.seq_mk _ _ q,lower_mk _ _ _ h,lower_mk _ _ _ k,
    Cell3.seq_mk _ _ m,lower_mk d (u.seq v p) (w.seq t q) h]
  exact Cell3.eq.mpr (interchange_paths _ _ _ _ p q h k _ _)

end Axis

namespace Cell3

theorem single_path (a : Action Z) : (single a).src = a.atSide false ∧
    (single a).dst = a.atSide true := ⟨rfl,rfl⟩

/-- Removing one simultaneous layer, allowing an identity layer on
a shorter path. This convention synchronizes a finite family of paths. -/
theorem peel {n : Nat} (h : a.count ≤ n+1) :
    ∃ (p q : Cell3 Z), p.Discrete ∧ q.count ≤ n ∧ p.src = a.src ∧
      p.dst = q.src ∧ q.dst = a.dst ∧ a = p.seq q := by
  obtain ⟨⟨x,y,l,r⟩,rfl⟩ := a.rep
  change l.length ≤ n+1 at h
  cases l with
  | nil =>
    obtain rfl := Run3.empty.mp r
    exact ⟨id x,id x,discrete_id Z x,Nat.zero_le _,rfl,rfl,rfl,(left (id x)).symm⟩
  | cons t l =>
    obtain ⟨rfl,k⟩ := Run3.cons_iff.mp r
    let q : Path3 Z := ⟨_,_,l,k⟩
    refine ⟨single t,ofPath q,discrete_single _,Nat.le_of_succ_le_succ h,rfl,rfl,rfl,?_⟩
    rw [single,seq_mk _ _ rfl]
    exact eq.mpr ⟨rfl,.refl _⟩

end Cell3
end WeakUnits.Rewriting
