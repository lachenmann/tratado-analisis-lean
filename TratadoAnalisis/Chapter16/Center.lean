import TratadoAnalisis.Chapter16.Composition
import TratadoAnalisis.Chapter16.Pieces

/-! §§16.1.5 y 16.4. Composición con valores en el dominio exterior y dos contraejemplos. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

variable {E : Set (El F)} {f : RFun D} {g : RFun E}

/-- Si todos los valores están en E, la composición se puede evaluar sobre D. -/
theorem effective_all (h : ∀ x, f x ∈ E) : effective f E = D :=
  Set.Subset.antisymm (effective_sub _ _) (fun x k => ⟨k, h ⟨x, k⟩⟩)

theorem near_same {P : Point D → Prop} (k : A ⊆ D) (t : D ⊆ A) :
    Near A a (fun x => P ⟨_, k x.property⟩) ↔ Near D a P := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, fun x h b => hr ⟨_, t x.property⟩ h b⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, fun x h b => hr ⟨_, k x.property⟩ h b⟩

theorem limit_same (k : A ⊆ D) (t : D ⊆ A) :
    HasLimit (restrictFun f k) a L ↔ HasLimit f a L :=
  ⟨fun h => ⟨derived_mono k h.1, fun ε =>
    (near_same (P := fun x => f x ∈ ball L ε) k t).mp (h.2 ε)⟩,
    fun h => h.restrict k (derived_mono t h.1)⟩

theorem direct_iff (em : ∀ p : Prop, p ∨ ¬p) (hf : HasLimit f a b)
    (hg : HasLimit g b M) (h : ∀ x, f x ∈ E) :
    HasLimit (D := D) (fun x => g ⟨_, h x⟩) a M ↔ Avoids f a b ∨ CenterValue g b M := by
  have t : D ⊆ effective f E := fun x hx => ⟨hx, h ⟨x, hx⟩⟩
  have k := effective_sub f E
  rw [← limit_same k t]
  exact (composition_iff em (f := f) (hf.restrict k (derived_mono t hf.1)) hg).trans
    (or_congr (near_same (P := fun x => f x ≠ b) k t) Iff.rfl)

theorem whole_acc (a : El F) : a ∈ derived Set.univ := open_acc (open_all F) (by trivial)

theorem punctured_whole_acc (a : El F) : a ∈ derived ({a} : Set (El F))ᶜ := by
  apply acc_iff.mpr
  intro r
  obtain ⟨x, k, t⟩ := ball_right a r
  exact ⟨x, ne_of_gt t, ne_of_gt t, k⟩

def zeroFun (F : OrderedFieldData.{u}) : RFun (Set.univ : Set (El F)) := fun _ => 0

theorem empty_effective (F : OrderedFieldData.{u}) :
    HasLimit (zeroFun F) 0 0 ∧ (0 : El F) ∈ derived ({0} : Set (El F))ᶜ ∧
    effective (zeroFun F) ({0} : Set (El F))ᶜ = ∅ ∧
    (0 : El F) ∉ derived (effective (zeroFun F) ({0} : Set (El F))ᶜ) := by
  have t : effective (zeroFun F) ({0} : Set (El F))ᶜ = ∅ := by
    apply empty_by
    rintro x ⟨_, h⟩
    exact h rfl
  refine ⟨limit_const _ (whole_acc _) _, punctured_whole_acc _, t, ?_⟩
  rw [t, derived_empty]
  exact fun k => k

variable (em : ∀ p : Prop, p ∨ ¬p)

def changedZero (F : OrderedFieldData.{u}) : RFun (Set.univ : Set (El F)) :=
  fun x => piece em (x.val = 0) 1 0

theorem changed_value (F : OrderedFieldData.{u}) :
    changedZero em F ⟨0, trivial⟩ = 1 := piece_yes em rfl _ _

theorem changed_limit (F : OrderedFieldData.{u}) : HasLimit (changedZero em F) 0 0 := by
  have h : HasLimit (zeroFun F) 0 0 := limit_const _ (whole_acc _) _
  exact (change_point (f := zeroFun F) (g := changedZero em F)
    (fun _ k => (piece_no em k _ _).symm)).mp h

/-- Ambas funciones tienden a cero, pero su composición es constante uno. -/
theorem composition_counterexample (F : OrderedFieldData.{u}) :
    HasLimit (zeroFun F) 0 0 ∧ HasLimit (changedZero em F) 0 0 ∧
    HasLimit (composeFun (changedZero em F) (zeroFun F)) 0 1 ∧
    ¬ HasLimit (composeFun (changedZero em F) (zeroFun F)) 0 0 := by
  have hd : effective (zeroFun F) Set.univ = Set.univ := effective_all (fun _ => trivial)
  have ha : (0 : El F) ∈ derived (effective (zeroFun F) Set.univ) := by
    rw [hd]
    exact whole_acc _
  have k : HasLimit (composeFun (changedZero em F) (zeroFun F)) 0 1 :=
    (limit_const _ ha 1).congr ⟨unitRad F, fun _ _ _ => (changed_value em F).symm⟩
  exact ⟨limit_const _ (whole_acc _) _, changed_limit em F, k,
    fun t => ne_of_gt (pos_one F) (k.unique em t)⟩

end

end TratadoAnalisis.Chapter16
