module
public import WeakUnits.Coloring

@[expose] public section

/-! # The fibre over a two-cell of the forgetful map on coloured two-cells -/
namespace WeakUnits.Rewriting.Board
open Orders Line Color

variable {P : Rules} {J K : Type} (D : Board P)

def Tracks (l : History (colored P J).rules) (c : D.Event → J) : Prop :=
  ∃ q, Route (overlap D.tile) D.order q ∧ Plot (tiles D.tile c) D.input q l D.output

def Marks (a : Cell (colored P J).rules) (c : D.Event → J) : Prop :=
  ∃ p, a = Cell.ofPath p ∧ p.src = read D.input ∧ D.Tracks p.steps c

variable {D} {l k : History (colored P J).rules} {c b : D.Event → J}
  {a t : Cell (colored P J).rules}

theorem Tracks.move (h : D.Tracks l c) (e : Exchange l k) : D.Tracks k c := by
  obtain ⟨q,r,g⟩ := h
  obtain ⟨p,u,s⟩ := g.move e
  exact ⟨p,r.trans s,u⟩

theorem Tracks.unique (h : D.Tracks l c) (g : D.Tracks l b) : c = b := by
  obtain ⟨q,r,h⟩ := h
  obtain ⟨p,s,g⟩ := g
  obtain ⟨t,v⟩ := plot_iff.mp h
  obtain ⟨u,w⟩ := plot_iff.mp g
  obtain rfl := t.rigid u ((slices r).symm.trans (slices s))
  exact funext (fun i => List.map_inj_left.mp (v.trans w.symm) i
    (r.perm.mem_iff.mp (D.finite i)))

theorem Tracks.exchange (h : D.Tracks l c) (g : D.Tracks k c) : Exchange l k := by
  obtain ⟨q,r,h⟩ := h
  obtain ⟨p,s,g⟩ := g
  obtain ⟨_,u,v⟩ := h.permute ((route_rev r).trans s)
  exact (u.det g).1 ▸ v

theorem Tracks.base (h : D.Tracks l c) : Exchange D.steps ((erase P J).word l) := by
  obtain ⟨q,r,h⟩ := h
  exact D.plot.exchange_iff.mpr ⟨q,(plot_iff.mp h).1,slices r⟩

theorem Tracks.map_tags (h : D.Tracks l c) (f : J → K) :
    D.Tracks ((map P f).word l) (f ∘ c) := by
  obtain ⟨q,r,h⟩ := h
  exact ⟨q,r,transfer h f⟩

theorem tracks_of_exchange [Inhabited J] (h : Exchange D.steps ((erase P J).word l)) :
    ∃ c, D.Tracks l c := by
  obtain ⟨q,g,r⟩ := D.plot.move h
  obtain ⟨c,t⟩ := label_list (r.perm.nodup D.nodup) (tags l)
    (by simpa [tags,Rename.word] using g.length)
  exact ⟨c,q,r,plot_iff.mpr ⟨g,t⟩⟩

theorem marks_mk {p : Path (colored P J).rules} :
    D.Marks (Cell.ofPath p) c ↔ p.src = read D.input ∧ D.Tracks p.steps c := by
  constructor
  · rintro ⟨q,h,e,t⟩
    obtain ⟨s,x⟩ := Cell.eq.mp h
    exact ⟨s.trans e,t.move x.symm⟩
  · exact fun ⟨e,t⟩ => ⟨p,rfl,e,t⟩

theorem Marks.unique (h : D.Marks a c) (g : D.Marks a b) : c = b := by
  obtain ⟨p,rfl⟩ := a.rep
  exact (marks_mk.mp h).2.unique (marks_mk.mp g).2

theorem Marks.same (h : D.Marks a c) (g : D.Marks t c) : a = t := by
  obtain ⟨p,rfl,s,v⟩ := h
  obtain ⟨q,rfl,r,w⟩ := g
  exact Cell.eq.mpr ⟨s.trans r.symm,v.exchange w⟩

theorem Marks.map_tags (h : D.Marks a c) (f : J → K) :
    D.Marks ((map P f).fill.act a) (f ∘ c) := by
  obtain ⟨p,rfl,s,v⟩ := h
  rw [Fill.act_mk,Rename.fill_path]
  exact marks_mk.mpr ⟨s,v.map_tags f⟩

theorem Marks.erase_eq (h : D.Marks a c) : (erase P J).fill.act a = D.state := by
  obtain ⟨p,rfl,s,v⟩ := h
  rw [Fill.act_mk,Rename.fill_path]
  exact Cell.eq.mpr ⟨s,v.base.symm⟩

theorem marks_of_erase [Inhabited J] (h : (erase P J).fill.act a = D.state) :
    ∃ c, D.Marks a c := by
  obtain ⟨p,rfl⟩ := a.rep
  rw [Fill.act_mk,Rename.fill_path] at h
  obtain ⟨s,x⟩ := Cell.eq.mp h
  obtain ⟨c,t⟩ := tracks_of_exchange (D := D) (l := p.steps) x.symm
  exact ⟨c,marks_mk.mpr ⟨s,t⟩⟩

theorem marks_total (c : D.Event → J) : ∃ a, D.Marks a c := by
  have ex {q : List D.Event} {x y l} (g : Plot D.tile x q l y) :
      ∃ k, Plot (tiles D.tile c) x q k y := by
    induction g with
    | nil => exact ⟨[],.nil _⟩
    | @cons _ _ _ i _ _ _ h _ ih =>
      obtain ⟨k,t⟩ := ih
      exact ⟨_,.cons ((paint P (c i)).draw h) t⟩
  obtain ⟨k,g⟩ := ex D.plot
  exact ⟨_,(marks_mk (p := ⟨_,_,k,g.run⟩)).mpr ⟨rfl,_,.refl _,g⟩⟩

end WeakUnits.Rewriting.Board
