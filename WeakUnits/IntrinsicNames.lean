module
public import WeakUnits.DisjointOrder

@[expose] public section

/-!
# Intrinsic identification of occurrence names

A change of representative and naming has a unique transport. It
preserves the strict order and composes literally, even when the
actions use repeated generators.
-/
namespace WeakUnits.Rewriting.Marked
open Histories
variable {P : Rules} {Z : Three P} {I J K : Type} {a b : Cell3 Z} {d : Axis}
    {p : Script Z I} {q : Script Z J} {r : Script Z K} {f : I → J} {g : J → K}

structure Realizes (p : Script Z I) (a : Cell3 Z) : Prop where
  enum : Enumerates (labels p)
  rep : a.Presents (plain p)

def Identifies (p : Script Z I) (q : Script Z J) (f : I → J) := Reach (repaint f p) q

theorem number_realizes (p : Path3 Z) : Realizes (number p.steps) (Cell3.ofPath p) :=
  ⟨⟨nd_number _,all_number _⟩,p,rfl,(plain_number _).symm⟩

theorem exists_script (a : Cell3 Z) :
    ∃ (n : Nat) (p : Script Z (Fin n)), Realizes p a := by
  obtain ⟨u,rfl⟩ := a.rep
  exact ⟨_,_,number_realizes u⟩

theorem Realizes.runs (h : Realizes p a) : Run3 a.src (plain p) a.dst := by
  obtain ⟨k,rfl,e⟩ := h.rep
  rw [← e]; exact k.runs

theorem Realizes.product (h : Realizes p a) (k : Realizes q b) (l : d.Fits a.src b.src) :
    Realizes (d.packed b.src a.dst p q) (d.lower a b) := by
  refine ⟨by rw [Axis.labels_packed]; exact h.enum.sum k.enum,?_⟩
  obtain ⟨u,rfl,m⟩ := h.rep
  obtain ⟨v,rfl,n⟩ := k.rep
  rw [Axis.lower_mk _ _ _ l,Axis.plain_packed]
  exact ⟨_,rfl,by simp only [Axis.path3,m,n,Cell3.src_mk,Cell3.dst_mk]⟩

theorem Realizes.identify (h : Realizes p a) (k : Realizes q a) :
    ∃ f, Identifies p q f := by
  obtain ⟨u,e,w⟩ := h.rep
  obtain ⟨v,t,z⟩ := k.rep
  have ex : Exchange3 (plain p) (plain q) := by
    rw [← w,← z]; exact (Cell3.eq.mp (e.symm.trans t)).2
  obtain ⟨l,s,m⟩ := lift_exchange (s := q) ex.symm rfl
  obtain ⟨f,rfl⟩ := repaint_of_plain h.enum.1 h.enum.2 m.symm
  exact ⟨f,s.symm⟩

theorem Identifies.refl (p : Script Z I) : Identifies p p id := by
  have e : repaint id p = p := eq_of_parts (by simp) (by simp)
  rw [Identifies,e]; exact Reach.refl _

theorem Identifies.trans (u : Identifies p q f) (v : Identifies q r g) :
    Identifies p r (g ∘ f) := by
  have e : repaint (g ∘ f) p = repaint g (repaint f p) := eq_of_parts (by simp) (by simp)
  rw [Identifies,e]; exact (Reach.repaint g u).trans v

theorem Identifies.unique {f' : I → J} (h : Enumerates (labels p)) (k : Enumerates (labels q))
    (u : Identifies p q f) (v : Identifies p q f') : f = f' := by
  have t := forget_unique k.1 (Reach.symm u) (Reach.symm v)
    ((plain_repaint _ _).trans (plain_repaint _ _).symm)
  exact h.map_ext (by rw [← labels_repaint,← labels_repaint,t])

theorem Identifies.inverse (h : Realizes p a) (k : Realizes q a) (u : Identifies p q f) :
    ∃ g, Identifies q p g ∧ (∀ i, g (f i) = i) ∧ ∀ j, f (g j) = j := by
  obtain ⟨g,v⟩ := k.identify h
  exact ⟨g,v,congrFun (Identifies.unique h.enum h.enum (u.trans v) (.refl p)),
    congrFun (Identifies.unique k.enum k.enum (v.trans u) (.refl q))⟩

theorem Identifies.iso [DecidableEq I] [DecidableEq J]
    (h : Realizes p a) (k : Realizes q a) (u : Identifies p q f) (i j : I) :
    before q (f i) (f j) ↔ before p i j := by
  obtain ⟨g,v,_,fg⟩ := u.inverse h k
  apply map_before h.enum k.enum _ _ i j
  · intro t w
    refine ⟨_,(Reach.symm v).trans (w.repaint g),?_⟩
    rw [labels_repaint,List.map_map,show f ∘ g = id from funext fg,List.map_id]
    exact .refl _
  intro s w
  refine ⟨_,(Reach.symm u).trans (w.repaint f),?_⟩
  rw [labels_repaint]; exact .refl _

theorem Realizes.discrete_iff [DecidableEq I] (h : Realizes p a) :
    a.Discrete ↔ ∀ i j, ¬ before p i j := by
  obtain ⟨u,rfl,e⟩ := h.rep
  rw [Cell3.discrete_iff]
  have r := number_realizes u
  obtain ⟨f,k⟩ := h.identify r
  obtain ⟨g,v,_,_⟩ := k.inverse h r
  exact ⟨fun t i j m => t _ _ ((k.iso h r _ _).mpr m),
    fun t i j m => t _ _ ((v.iso r h _ _).mpr m)⟩

end WeakUnits.Rewriting.Marked
