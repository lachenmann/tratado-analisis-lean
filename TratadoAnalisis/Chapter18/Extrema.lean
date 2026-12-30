import TratadoAnalisis.Chapter18.CompactImage

/-! §§18.5.3–5. Los extremos de un compacto no vacío le pertenecen.
La imagen proporciona dos puntos de extremo sin elegir una sección. -/

namespace TratadoAnalisis.Chapter18

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17
open AbstractCompleteness.Manual0008

noncomputable section

variable {F : OrderedFieldData.{u}} {D K : Set (El F)} {a b : El F}
variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em C in
theorem exists_inf (hne : K.Nonempty) (hb : ∃ b, ∀ x ∈ K, b ≤ x) :
    ∃ c, (∀ x ∈ K, c ≤ x) ∧ ∀ d, (∀ x ∈ K, d ≤ x) → d ≤ c := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨b, h⟩ := hb
  have ne : encode K ≠ ∅ := by
    intro e
    have t := mem_encode.mpr hx
    rw [e] at t
    exact ZFSet.notMem_empty _ t
  have bound (d : El F) (hd : ∀ y ∈ K, d ≤ y) :
      IsLowerBound F.S (encode K) F.ord d.val := by
    refine ⟨d.mem, fun v hv => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (ZFSet.mem_sep.mp hv).2
    exact hd y hy
  obtain ⟨s, hs⟩ := TA_PRO_00076_infimum_from_supremum_manual em _ _ _ _ _ _ _ C
    (encoded_sub K) ne ⟨b.val, bound b h⟩
  exact ⟨⟨s, hs.1.1⟩, fun y hy => hs.1.2 _ (mem_encode.mpr hy),
    fun d hd => hs.2 _ (bound d hd)⟩

include em in
/-- Si el supremo fuera exterior, el extremo izquierdo de una bola
disjunta del conjunto también sería cota superior. -/
theorem closed_sup_mem (h : ClosedSet K) (hu : ∀ x ∈ K, x ≤ b)
    (hs : ∀ d, (∀ x ∈ K, x ≤ d) → b ≤ d) : b ∈ K := by
  apply recover_prop em
  intro k
  obtain ⟨r, hr⟩ := h b k
  refine not_lt_of_ge (hs (b - r.val) ?_) (sub_small b r.property)
  intro x hx
  exact le_of_no_lt em fun t =>
    hr (mem_ball.mpr ⟨t, lt_of_le_of_lt (hu x hx) (lt_plus b r.property)⟩) hx

include em in
theorem closed_inf_mem (h : ClosedSet K) (hl : ∀ x ∈ K, a ≤ x)
    (hi : ∀ d, (∀ x ∈ K, d ≤ x) → d ≤ a) : a ∈ K := by
  apply recover_prop em
  intro k
  obtain ⟨r, hr⟩ := h a k
  refine not_lt_of_ge (hi (a + r.val) ?_) (lt_plus a r.property)
  intro x hx
  exact le_of_no_lt em fun t =>
    hr (mem_ball.mpr ⟨lt_of_lt_of_le (sub_small a r.property) (hl x hx), t⟩) hx

include em C in
theorem compact_extrema (hK : Compact K) (hne : K.Nonempty) :
    ∃ m ∈ K, ∃ M ∈ K, ∀ x ∈ K, m ≤ x ∧ x ≤ M := by
  obtain ⟨h, l, u, t⟩ := (heine_borel em C).mp hK
  obtain ⟨m, hl, hi⟩ := exists_inf em C hne ⟨l, fun _ k => (t k).1⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨M, hu, hs⟩ := exists_sup C (b := u) hx (fun _ k => (t k).2)
  exact ⟨m, closed_inf_mem em h hl hi, M, closed_sup_mem em h hu hs,
    fun x hx => ⟨hl x hx, hu x hx⟩⟩

include em C in
theorem weierstrass {f : RFun K} (hK : Compact K) (hne : K.Nonempty) (hf : Cont f) :
    ∃ p q : Point K, ∀ x, f p ≤ f x ∧ f x ≤ f q := by
  obtain ⟨x, hx⟩ := hne
  have ne : (imageSet f).Nonempty := ⟨_, ⟨x, hx⟩, rfl⟩
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, h⟩ := compact_extrema em C (compact_image em hK hf) ne
  exact ⟨p, q, fun z => h _ ⟨z, rfl⟩⟩

include em C in
theorem weierstrass_restrict {f : RFun D} (hK : Compact K) (hne : K.Nonempty)
    (hf : Cont f) (sub : K ⊆ D) :
    ∃ p q : Point K, ∀ x, restrictFun f sub p ≤ restrictFun f sub x ∧
      restrictFun f sub x ≤ restrictFun f sub q :=
  weierstrass em C hK hne (hf.restrict sub)

include em C in
theorem weierstrass_segment {f : RFun (closedSegment a b)} (hab : a ≤ b) (hf : Cont f) :
    ∃ p q : Point (closedSegment a b), ∀ x, f p ≤ f x ∧ f x ≤ f q :=
  weierstrass em C (compact_closedSegment em C a b) ⟨a, le_rfl, hab⟩ hf

/-- La imagen vacía admite cotas, pero no puntos de extremo. -/
theorem empty_extrema (f : RFun (∅ : Set (El F))) :
    imageSet f = ∅ ∧ BoundedFun f ∧ ¬ ∃ p : Point (∅ : Set (El F)), ∀ x, f p ≤ f x := by
  refine ⟨empty_by ?_, ⟨0, le_rfl, fun x => False.elim x.property⟩, ?_⟩
  · rintro _ ⟨p, _⟩
    exact p.property
  · rintro ⟨p, _⟩
    exact p.property

variable {f g : RFun K}

include em C in
theorem compact_separation (hK : Compact K) (hne : K.Nonempty) (hg : Cont g)
    (hz : ∀ x, g x ≠ 0) : ∃ m, 0 < m ∧ ∀ x, m ≤ mag (g x) := by
  obtain ⟨p, _, h⟩ := weierstrass em C hK hne hg.absolute
  exact ⟨mag (g p), mag_strict (hz p), fun x => (h x).1⟩

include em C in
theorem compact_positive (hK : Compact K) (hne : K.Nonempty) (hg : Cont g)
    (hp : ∀ x, 0 < g x) : ∃ m, 0 < m ∧ ∀ x, m ≤ g x := by
  obtain ⟨p, _, h⟩ := weierstrass em C hK hne hg
  exact ⟨g p, hp p, fun x => (h x).1⟩

theorem nonzero_full (hz : ∀ x, g x ≠ 0) : nonzeroDomain g = K :=
  Set.ext fun x => ⟨fun h => nonzero_sub g h, fun h => ⟨h, hz ⟨x, h⟩⟩⟩

theorem reciprocal_bound {m : El F} (hm : 0 < m) (h : ∀ x, m ≤ mag (g x))
    (x : Point (nonzeroDomain g)) : mag (reciprocalFun g x) ≤ recip m (ne_of_gt hm) := by
  apply (Chapter12.scale _ _ hm).mp
  rw [inv_times]
  have k := mul_left (h ⟨_, nonzero_sub g x.property⟩) (mag_pos (reciprocalFun g x))
  change mag (reciprocalFun g x) * m ≤
    mag (reciprocalFun g x) * mag (restrictFun g (nonzero_sub g) x) at k
  rwa [← mag_mul, reciprocal_value, mag_one] at k

include em C in
theorem compact_quotients (hK : Compact K) (hne : K.Nonempty) (hf : Cont f) (hg : Cont g)
    (hz : ∀ x, g x ≠ 0) :
    nonzeroDomain g = K ∧ Cont (reciprocalFun g) ∧ Cont (quotientFun f g) ∧
    BoundedFun (quotientFun f g) ∧ ∃ m, ∃ hm : 0 < m, (∀ x, m ≤ mag (g x)) ∧
      ∀ x, mag (reciprocalFun g x) ≤ recip m (ne_of_gt hm) := by
  obtain ⟨m, hm, h⟩ := compact_separation em C hK hne hg hz
  have sep : Separated g := ⟨m, hm, fun x => h ⟨_, nonzero_sub g x.property⟩⟩
  exact ⟨nonzero_full hz, hg.reciprocal, hf.quotient hg,
    (bounded_on_compact em C hK hf).quotient sep, m, hm, h, reciprocal_bound hm h⟩

end

end TratadoAnalisis.Chapter18
