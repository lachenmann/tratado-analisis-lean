import TratadoAnalisis.Chapter21.Criterion

/-! §21.8.2. Las oscilaciones sin ponderar suman la diferencia absoluta entre extremos. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

inductive Variation (f : RFun D) : {a b : El F} → Partition a b → El F → Prop
  | leaf {a b m M : El F} (h : a < b) (k : LocalExtrema f a b m M) :
      Variation f (.leaf h) (M-m)
  | join {a c b s t : El F} {p : Partition a c} {q : Partition c b}
      (h : Variation f p s) (k : Variation f q t) : Variation f (p.join q) (s+t)

theorem monotone_variation (h : Increasing f ∨ Decreasing f) (p : Partition a b)
    (sub : closedSegment a b ⊆ D) :
    Variation f p (mag (f ⟨b,sub ⟨p.lt.le,le_rfl⟩⟩ - f ⟨a,sub ⟨le_rfl,p.lt.le⟩⟩)) := by
  have inc (k : Increasing f) :
      Variation f p (f ⟨b,sub ⟨p.lt.le,le_rfl⟩⟩ - f ⟨a,sub ⟨le_rfl,p.lt.le⟩⟩) := by
    induction p with
    | leaf h => exact .leaf h (k.extrema _ _ h.le)
    | join p q ih ik =>
      have z := (ih (Set.Subset.trans (seg_sub le_rfl q.lt.le) sub)).join
        (ik (Set.Subset.trans (seg_sub p.lt.le le_rfl) sub))
      rwa [plus_comm,sub_chain] at z
  have dec (k : Decreasing f) :
      Variation f p (f ⟨a,sub ⟨le_rfl,p.lt.le⟩⟩ - f ⟨b,sub ⟨p.lt.le,le_rfl⟩⟩) := by
    clear inc
    induction p with
    | leaf h => exact .leaf h (k.extrema _ _ h.le)
    | join p q ih ik =>
      have z := (ih (Set.Subset.trans (seg_sub le_rfl q.lt.le) sub)).join
        (ik (Set.Subset.trans (seg_sub p.lt.le le_rfl) sub))
      rwa [sub_chain] at z
  let x : Point D := ⟨a,sub ⟨le_rfl,p.lt.le⟩⟩
  let y : Point D := ⟨b,sub ⟨p.lt.le,le_rfl⟩⟩
  rcases h with k | k
  · rw [mag_of_nonneg ((sub_nonneg_iff _ _).mpr (k x y p.lt.le))]
    exact inc k
  · rw [dist_symm,mag_of_nonneg ((sub_nonneg_iff _ _).mpr (k x y p.lt.le))]
    exact dec k

theorem Variation.bound {p : Partition a b} {δ : Rad F} (h : Variation f p s)
    (k : Darboux f p l u) (sub : closedSegment a b ⊆ D) (fin : Fine p δ) :
    u-l ≤ δ.val*s := by
  induction h generalizing l u with
  | @leaf a b m M h q =>
    obtain ⟨rfl,rfl⟩ := k.unique (.leaf h q)
    have ha : a ∈ closedSegment a b := ⟨le_rfl,h.le⟩
    have z := q.bounds ⟨a,sub ha⟩ ha
    have e : b-a < δ.val := fin
    have t := mul_le_el e.le ((sub_nonneg_iff _ _).mpr (le_trans z.1 z.2))
    rw [times_minus (b-a),times_comm _ M,times_comm _ m] at t
    exact t
  | join _ _ ih ik =>
    cases k with
    | join v w =>
      rw [add_gap,times_plus]
      exact add_le_add_el
        (ih v (Set.Subset.trans (seg_sub le_rfl w.bracket.order) sub) fin.1)
        (ik w (Set.Subset.trans (seg_sub v.bracket.order le_rfl) sub) fin.2)

theorem Variation.equal_width {p : Partition a b} (h : Variation f p s)
    (k : Darboux f p l u) (reg : p.All (fun x y => y-x = r)) : u-l = r*s := by
  induction h generalizing l u with
  | @leaf a b m M h q =>
    obtain ⟨rfl,rfl⟩ := k.unique (.leaf h q)
    change b-a = r at reg
    rw [reg,times_minus,times_comm r M,times_comm r m]
  | join _ _ ih ik =>
    cases k with
    | join v w => rw [add_gap,ih v reg.1,ik w reg.2,times_plus]

end

end TratadoAnalisis.Chapter21
