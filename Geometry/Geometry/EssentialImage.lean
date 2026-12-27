module
public import Geometry.LocalizationTransport

@[expose] public section

/-! # Essential images and essential surjectivity of the marked localization map -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related Inverses Categorical Pair diagrams pointIn Same interval bit atBit)
variable {X Y Z T K : SSet.{u}}
namespace Image
open SSet.HomotopyCategory (mk)

def Linked {X : SSet.{u}} (x y : X _⦋0⦌) : Prop := Nonempty (mk (X := X) x ≅ mk (X := X) y)

variable {x y z : X _⦋0⦌}

theorem Linked.refl (x : X _⦋0⦌) : Linked (X := X) x x := ⟨Iso.refl _⟩

theorem Linked.symm (a : Linked (X := X) x y) : Linked (X := X) y x := ⟨a.some.symm⟩

theorem Linked.trans (a : Linked (X := X) x y) (b : Linked (X := X) y z) :
    Linked (X := X) x z := ⟨a.some ≪≫ b.some⟩

theorem Linked.map (a : Linked (X := X) x y) (f : X ⟶ Y) :
    Linked (X := Y) (f.app _ x) (f.app _ y) :=
  ⟨(mapHomotopyCategory f).mapIso a.some⟩

theorem link {f g : X ⟶ Y} (h : Related f g) (x : X _⦋0⦌) :
    Linked (X := Y) (f.app _ x) (g.app _ x) :=
  ⟨h.iso.some.app (mk x)⟩

def Range (i : X ⟶ Y) (y : Y _⦋0⦌) := ∃ x, Linked (X := Y) (i.app _ x) y

theorem contains (i : X ⟶ Y) (x : X _⦋0⦌) : Range i (i.app _ x) :=
  ⟨x,Linked.refl _⟩

def Onto (i : X ⟶ Y) : Prop := ∀ y, Range i y

theorem Onto.comp {i : X ⟶ Y} {j : Y ⟶ Z} (h : Onto i) (d : Onto j) :
    Onto (i ≫ j) := by
  intro z
  obtain ⟨y,e⟩ := d z
  obtain ⟨x,r⟩ := h y
  exact ⟨x,(r.map j).trans e⟩


theorem two (z : interval.{u} _⦋0⦌) : z = bit 0 ∨ z = bit 1 := by
  have e : z = bit (z.down 0) := ULift.ext (by funext k; fin_cases k; rfl)
  have d : z.down 0 = 0 ∨ z.down 0 = 1 :=
    (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) _
  rw [e]
  exact d.imp (congrArg bit) (congrArg bit)

variable {P : X _⦋0⦌ → Prop}

theorem full_iso [X.Quasicategory] (z : (full P : SSet) _⦋1⦌)
    (h : IsoEdge (X := X) z.val) : IsoEdge (X := (full P : SSet)) z := by
  obtain ⟨p,a⟩ := Joyal.extend (edgeOf (X := X) z.val) h
  have w : ∀ t, P (p.app _ t) := by
    intro t
    change p.app _ (SimplicialHo.arc 0 1).edge = z.val at a
    rcases two t with rfl|rfl
    · have l := ((SimplicialHo.arc 0 1).map p).src_eq
      rw [Edge.map_edge,a] at l
      exact (congrArg P l).mp (full_at ((full P : SSet).δ 1 z))
    have r := ((SimplicialHo.arc 0 1).map p).tgt_eq
    rw [Edge.map_edge,a] at r
    exact (congrArg P r).mp (full_at ((full P : SSet).δ 0 z))
  exact (isIso_iff (edgeOf (X := (full P : SSet)) z)).mp
    (iso_of_extend _ (fullLift (P := P) p w) (Subtype.ext a))

theorem full_related {f g : Y ⟶ (full P : SSet)}
    (h : Related (f ≫ (full P).ι) (g ≫ (full P).ι)) : Related f g := by
  obtain ⟨t,l,r⟩ := h
  have d : ∀ y, P (t.app _ y) := by
    rintro ⟨i,y⟩
    rcases two i with rfl|rfl
    · exact (congrArg P (ConcreteCategory.congr_hom (NatTrans.congr_app l _) y)).mpr
        (full_at (f.app _ y))
    exact (congrArg P (ConcreteCategory.congr_hom (NatTrans.congr_app r _) y)).mpr
      (full_at (g.app _ y))
  refine ⟨fullLift (P := P) t d, (cancel_mono (full P).ι).mp ?_,(cancel_mono (full P).ι).mp ?_⟩
  · rw [Category.assoc,fullLift_ι,l]
  rw [Category.assoc,fullLift_ι,r]

theorem localization_onto {W : X _⦋1⦌ → Prop} {i : X ⟶ Y}
    (h : Marked.ExtensionTest W i) : Onto i := by
  let _ := h.target
  let P := Range i
  let _ := full_quasi P
  let j := fullLift (P := P) i (contains i)
  have k : Marked.Inverts W j := by
    intro e w
    exact full_iso (P := P) (j.app _ e) (h.arrows e w)
  obtain ⟨r,q⟩ := h.extend j k
  have a : Related (r ≫ (full P).ι) (𝟙 Y) := h.unique (by rw [← Category.assoc,q,Category.comp_id]; rfl)
  intro y
  obtain ⟨x,hx⟩ := full_at (r.app _ y)
  exact ⟨x,hx.trans (link a y)⟩

end Image
end
end WeakUnits.Geometry.Joyal
