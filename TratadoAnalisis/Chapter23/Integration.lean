import TratadoAnalisis.Chapter23.Majorant
import TratadoAnalisis.Chapter21.Intervals
import TratadoAnalisis.Chapter21.Algebra

/-! §§23.4.1–4 y 23.7.6. Perturbación de rectángulos, integración y sumación. -/

namespace TratadoAnalisis.Chapter23

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {D A B : Set (El F)}

open Chapter21

variable {s : FunSeq D} {f g : RFun D} {a b l u η L M : El F}

theorem difference_controls (h : ∀ x, mag (f x - g x) ≤ η) :
    Controls (subFun f g) a b (-η) η :=
  fun p _ => (mag_le _ _).mp (h p)

theorem perturb_bounded (k : BoundedOn g a b) (h : ∀ x, mag (f x - g x) ≤ η) :
    BoundedOn f a b := by
  obtain ⟨m, n, hk⟩ := k
  refine ⟨m-η, n+η, fun x hx => ?_⟩
  obtain ⟨t, w⟩ := (mag_le _ _).mp (h x)
  have e : g x + (f x - g x) = f x := (plus_comm _ _).trans (minus_plus _ _)
  exact ⟨e ▸ add_le_add_el (hk x hx).1 t, e ▸ add_le_add_el (hk x hx).2 w⟩

/-- Añadir el rectángulo de la diferencia conserva los cortes de la
partición. La pérdida en cada lado es la tolerancia por la longitud. -/
theorem perturb_bracket (k : Bracket g a b l u) (h : ∀ x, mag (f x - g x) ≤ η) :
    Bracket f a b (l - η*(b-a)) (u + η*(b-a)) := by
  have t := k.add (.cell k.order (difference_controls h))
  have e : addFun g (subFun f g) = f :=
    funext fun x => (plus_comm (g x) (f x - g x)).trans (minus_plus _ _)
  rwa [e, neg_times] at t

theorem perturb_gap (k : Bracket g a b l u) (h : ∀ x, mag (f x - g x) ≤ η) :
    ∃ i j, Bracket f a b i j ∧ j - i = u - l + (η*(b-a) + η*(b-a)) := by
  refine ⟨_, _, perturb_bracket k h, ?_⟩
  change (u + η*(b-a)) - (l + -(η*(b-a))) = _
  rw [add_gap]
  change u-l + (η*(b-a) + - -(η*(b-a))) = _
  rw [neg_neg_el]

theorem length_scale (k : a ≤ b) (ε : Rad F) :
    ∃ η : El F, 0 < η ∧ η * (b-a) < ε.val := by
  have p := (sub_nonneg_iff _ _).mpr k
  let r := dividedRadius ε (enlarged p)
  refine ⟨r.val, r.property, ?_⟩
  have t := (scale_lt _ _ r.property).mpr (lt_plus (b-a) (pos_one F))
  rw [times_comm _ r.val, times_comm (b-a+1)] at t
  exact lt_of_lt_of_eq t (div_cancel ε.val (ne_of_gt (enlarged p).property))

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em C in
theorem UniformLimit.integrable (h : UniformLimit s f) (hi : ∀ n, Integrable (s n) a b) :
    Integrable f a b := by
  obtain ⟨_, i⟩ := hi 0
  apply integrable_of_gap em C i.order i.domain
  · obtain ⟨N, t⟩ := h _ (pos_one F)
    obtain ⟨_, p⟩ := hi N
    apply perturb_bounded p.bounded (η := 1)
    intro x
    rw [dist_symm]
    exact (t N le_rfl x).le
  intro ε
  obtain ⟨η, p, q⟩ := length_scale i.order (halfRadius (halfRadius ε))
  obtain ⟨N, t⟩ := h η p
  obtain ⟨_, j⟩ := hi N
  obtain ⟨_, _, k, e⟩ := j.gap (halfRadius ε)
  have u : ∀ x, mag (f x - s N x) ≤ η := by
    intro x
    rw [dist_symm]
    exact (t N le_rfl x).le
  obtain ⟨l, r, z, w⟩ := perturb_gap k u
  exact ⟨l, r, z, w.symm ▸ sum_small (ε := ε) e (sum_small (ε := halfRadius ε) q q)⟩

include em in
theorem integral_error (hf : HasIntegral f a b L) (hg : HasIntegral g a b M)
    (h : ∀ x, mag (f x - g x) ≤ η) : mag (L-M) ≤ η*(b-a) := by
  have t := (hf.sub hg).bounds em (difference_controls h)
  rw [neg_times] at t
  exact (mag_le _ _).mpr t

include em in
theorem integral_limit {v : RealSeq F} (h : UniformLimit s f)
    (k : ∀ n, HasIntegral (s n) a b (v n)) (hf : HasIntegral f a b L) : v ⟶ᵣ L := by
  intro ε e
  obtain ⟨η, p, q⟩ := length_scale hf.order ⟨ε, e⟩
  obtain ⟨N, t⟩ := h η p
  exact ⟨N, fun n hn => lt_of_le_of_lt
    (integral_error em (k n) hf fun x => (t n hn x).le) q⟩

include em C in
theorem integral_interchange (h : UniformLimit s f) (hi : ∀ n, Integrable (s n) a b) :
    ∃ L, HasIntegral f a b L ∧ (fun n => integral em (hi n)) ⟶ᵣ L := by
  obtain ⟨L, t⟩ := h.integrable em C hi
  exact ⟨L, t, integral_limit em h (fun n => integral_spec em (hi n)) t⟩

include em in
theorem accumulated_uniform {v : FunSeq (closedSegment a b)} {g : RFun (closedSegment a b)}
    (hab : a < b) (h : UniformLimit s f)
    (k : ∀ n x, HasIntegral (s n) a x.val (v n x)) (t : ∀ x, HasIntegral f a x.val (g x)) :
    UniformLimit v g := by
  intro ε e
  obtain ⟨η, p, q⟩ := length_scale hab.le ⟨ε, e⟩
  obtain ⟨N, u⟩ := h η p
  refine ⟨N, fun n hn x => lt_of_le_of_lt (le_trans
    (integral_error em (k n x) (t x) fun y => (u n hn y).le) ?_) q⟩
  exact mul_left (diff_mono x.property.2 le_rfl) p.le

theorem integrate_partial {v : RealSeq F} (h : ∀ n, HasIntegral (s n) a b (v n)) (n : Nat) :
    HasIntegral (partialSums s n) a b (sums v n) := by
  induction n with
  | zero => exact h 0
  | succ n ih => exact ih.add (h _)

include em C in
theorem dominated_integral {v : RealSeq F} (hm : Nonneg v) (hs : Summable v)
    (h : ∀ n x, mag (s n x) ≤ v n) (hi : ∀ n, Integrable (s n) a b) :
    ∃ f L, UniformLimit (partialSums s) f ∧ HasIntegral f a b L ∧
      SumsTo (fun n => integral em (hi n)) L := by
  obtain ⟨f, k⟩ := (weierstrass_test em C hm hs h).2
  have t := integrate_partial (s := s) (v := fun n => integral em (hi n))
    (fun n => integral_spec em (hi n))
  obtain ⟨L, p⟩ := k.integrable em C (fun n => ⟨_, t n⟩)
  exact ⟨f, L, k, p, integral_limit em k t p⟩

end

end TratadoAnalisis.Chapter23
