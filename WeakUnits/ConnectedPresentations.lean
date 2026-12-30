module
public import WeakUnits.RelabelPresentations
public import WeakUnits.FreePresentations

@[expose] public section

/-! # Relabelling connects exactly the same punctured presentations -/
namespace WeakUnits.Theta.Positive.PureSite.Term
open Site Ordinary Bar
noncomputable section
variable {n : Nat} {P Q : SetPre (siteCat n)}
    {J K : Category.{0,0}} {p : Cell P} {q : Cell Q}

/-- Map a zigzag without choosing a direction for its edges. -/
def route_image (F : Ordinary.Fun J K) {i : J.Obj} :
    ∀ {j}, Obstruction.Route J.Hom i j → Obstruction.Route K.Hom (F.obj i) (F.obj j)
  | _, .start => .start
  | _, .next r f => .next (route_image F r) (F.map f)
  | _, .prev r f => .prev (route_image F r) (F.map f)

theorem connected_retract (F : Ordinary.Fun J K) (G : Ordinary.Fun K J)
    (r : Bar.Change (Bar.seq G F) (Bar.ident K))
    (h : ∃ i, Obstruction.Connected J.Hom i) : ∃ i, Obstruction.Connected K.Hom i := by
  obtain ⟨i,d⟩ := h
  refine ⟨F.obj i,fun k => ?_⟩
  obtain ⟨l⟩ := d (G.obj k)
  exact ⟨.next (route_image F l) (r.val k)⟩

def HasRoutes (p : Cell P) := ∃ i, Obstruction.Connected (presentations p).Hom i

theorem routes_iff (u : SetIso P Q) (p : Cell P) :
    HasRoutes p ↔ HasRoutes (u.to.app p) :=
  ⟨connected_retract _ _ (rechange u p),connected_retract _ _ (unchange u p)⟩

theorem factor_iff (u : SetIso P Q) (p r : Cell P) :
    Factor P p r ↔ Factor Q (u.to.app p) (u.to.app r) := by
  refine ⟨factor_image u.to,fun h => ?_⟩
  have a := factor_image u.inv h
  rwa [u.left,u.left] at a

end
end WeakUnits.Theta.Positive.PureSite.Term
