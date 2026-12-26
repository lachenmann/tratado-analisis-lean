import TratadoAnalisis.Chapter17.Core

/-! §17.4. Continuidad puntual y global de las operaciones en sus dominios efectivos. -/

namespace TratadoAnalisis.Chapter17

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {f g : RFun D} {a : Point D}

def constFun (D : Set (El F)) (c : El F) : RFun D := fun _ => c
def inclusion (D : Set (El F)) : RFun D := fun x => x.val

theorem basic_graphs (D : Set (El F)) (c : El F) :
    (∃! t, Represents (constFun D c) t) ∧ (∃! t, Represents (inclusion D) t) :=
  ⟨funTriple_unique _, funTriple_unique _⟩

theorem continuous_const (D : Set (El F)) (c : El F) : Cont (constFun D c) :=
  fun _ ε => ⟨unitRad F, fun _ _ => center c ε⟩

theorem continuous_inclusion (D : Set (El F)) : Cont (inclusion D) :=
  fun _ ε => ⟨ε, fun _ h => h⟩

theorem ContAt.bounded (hg : ContAt g a) :
    ∃ r : Rad F, ∀ x : Point D, x.val ∈ ball a.val r → mag (g x) < mag (g a) + 1 := by
  obtain ⟨r, hr⟩ := hg (unitRad F)
  refine ⟨r, fun x k => ?_⟩
  have h := mag_add (g x - g a) (g a)
  rw [minus_plus] at h
  rw [plus_comm]
  exact lt_of_le_of_lt h ((translate_lt _ _ _).mpr (hr x k))

theorem ContAt.absolute (hf : ContAt f a) : ContAt (absFun f) a := by
  intro ε
  obtain ⟨r, hr⟩ := hf ε
  exact ⟨r, fun x k => lt_of_le_of_lt (reverse_triangle (f x) (f a)) (hr x k)⟩

theorem ContAt.separated (hg : ContAt g a) (m : g a ≠ 0) :
    0 < half (mag (g a)) ∧ ∃ r : Rad F, ∀ x : Point D, x.val ∈ ball a.val r →
      half (mag (g a)) < mag (g x) := by
  have p := half_pos (mag_strict m)
  obtain ⟨r, hr⟩ := hg.absolute ⟨_, p⟩
  refine ⟨p, r, fun x k => ?_⟩
  have h : mag (g a) - half (mag (g a)) < mag (g x) := (mem_ball.mp (hr x k)).1
  have e : mag (g a) - half (mag (g a)) = half (mag (g a)) := by
    apply plus_cancel (z := half (mag (g a)))
    rw [minus_plus, twice_half]
  rwa [e] at h

theorem ContAt.nonzero_domain (hg : ContAt g a) (m : g a ≠ 0) :
    a.val ∈ nonzeroDomain g ∧ ∃ r : Rad F,
      nonzeroDomain g ∩ ball a.val r = D ∩ ball a.val r := by
  obtain ⟨p, r, hr⟩ := hg.separated m
  refine ⟨⟨a.property, m⟩, r, Set.ext fun x => ⟨fun k => ⟨nonzero_sub g k.1, k.2⟩, ?_⟩⟩
  intro k
  refine ⟨⟨k.1, ?_⟩, k.2⟩
  intro e
  have t := hr ⟨x, k.1⟩ k.2
  rw [e, mag_zero] at t
  exact lt_asymm p t

/- Estimaciones comunes a las pruebas puntuales y uniformes. -/
theorem common_radius (r s : Rad F) : ∃ t : Rad F, t.val ≤ r.val ∧ t.val ≤ s.val :=
  (comparable r.val s.val).elim (fun h => ⟨r, le_rfl, h⟩) (fun h => ⟨s, h, le_rfl⟩)

def halfRadius (ε : Rad F) : Rad F := ⟨_, half_pos ε.property⟩

def dividedRadius (ε K : Rad F) : Rad F :=
  ⟨ε.val * recip K.val (ne_of_gt K.property), mul_pos_el ε.property (recip_pos K.property)⟩

theorem scaled_error {ε K : Rad F} {c t : El F} (hc : c ≤ K.val)
    (h : t < (dividedRadius ε K).val) (p : 0 ≤ t) : c * t < ε.val := by
  have k := (scale_lt _ _ K.property).mpr h
  change t * K.val < ε.val * recip K.val (ne_of_gt K.property) * K.val at k
  rw [div_cancel, times_comm] at k
  exact lt_of_le_of_lt (mul_le_el hc p) k

theorem add_close {ε : Rad F} {x y u v : El F} (h : x ∈ ball y (halfRadius ε))
    (k : u ∈ ball v (halfRadius ε)) : x + u ∈ ball (y + v) ε := by
  change mag ((x + u) - (y + v)) < ε.val
  rw [← minus_sum]
  exact error_add h k

theorem mul_close {ε A B : Rad F} {x y u v : El F} (hy : mag y ≤ A.val) (hu : mag u ≤ B.val)
    (h : x ∈ ball y (dividedRadius (halfRadius ε) B))
    (k : u ∈ ball v (dividedRadius (halfRadius ε) A)) : x * u ∈ ball (y * v) ε := by
  have s : mag (u * (x-y)) < half ε.val := by
    rw [mag_mul]
    exact scaled_error (ε := halfRadius ε) (K := B) hu h (mag_pos _)
  have t : mag (y * (u-v)) < half ε.val := by
    rw [mag_mul]
    exact scaled_error (ε := halfRadius ε) (K := A) hy k (mag_pos _)
  have l := error_add s t
  rw [times_minus, times_minus, times_comm u x, times_comm u y, sub_chain] at l
  exact l

def inverseTolerance (ε A B : Rad F) : Rad F :=
  ⟨ε.val * (A.val * B.val), mul_pos_el ε.property (mul_pos_el A.property B.property)⟩

theorem reciprocal_close {ε A B : Rad F} {x y : El F} (hx : x ≠ 0) (hy : y ≠ 0)
    (p : A.val ≤ mag x) (q : B.val ≤ mag y) (h : x ∈ ball y (inverseTolerance ε A B)) :
    recip x hx ∈ ball (recip y hy) ε := by
  change mag (recip x hx - recip y hy) < ε.val
  apply (scale_lt _ _ (mul_pos_el (mag_strict hx) (mag_strict hy))).mp
  rw [reciprocal_error]
  exact lt_of_lt_of_le h (mul_left (product_le p q B.property.le (mag_pos _)) ε.property.le)

theorem ContAt.add (hf : ContAt f a) (hg : ContAt g a) : ContAt (addFun f g) a := by
  intro ε
  obtain ⟨r, hr⟩ := hf (halfRadius ε)
  obtain ⟨s, hs⟩ := hg (halfRadius ε)
  obtain ⟨δ, p, q⟩ := common_radius r s
  exact ⟨δ, fun x k => add_close (hr x (smaller_ball p k)) (hs x (smaller_ball q k))⟩

theorem ContAt.mul (hf : ContAt f a) (hg : ContAt g a) : ContAt (mulFun f g) a := by
  intro ε
  let A : Rad F := ⟨_, upper_pos (f a)⟩
  let B : Rad F := ⟨_, upper_pos (g a)⟩
  obtain ⟨t, ht⟩ := hg.bounded
  obtain ⟨r, hr⟩ := hf (dividedRadius (halfRadius ε) B)
  obtain ⟨s, hs⟩ := hg (dividedRadius (halfRadius ε) A)
  obtain ⟨w, p, q⟩ := common_radius r s
  obtain ⟨δ, l, m⟩ := common_radius w t
  refine ⟨δ, fun x k => ?_⟩
  have b := smaller_ball l k
  exact mul_close (A := A) (B := B) (lt_plus _ (pos_one F)).le (ht x (smaller_ball m k)).le
    (hr x (smaller_ball p b)) (hs x (smaller_ball q b))

theorem ContAt.scale (hf : ContAt f a) (c : El F) : ContAt (scaleFun c f) a :=
  (continuous_const D c a).mul hf

theorem neg_scale (f : RFun D) : scaleFun (-1) f = fun x => -f x := by
  funext x
  rw [scaleFun, neg_times, one_times]

theorem ContAt.neg (hf : ContAt f a) : ContAt (D := D) (fun x => -f x) a := by
  rw [← neg_scale]
  exact hf.scale _

theorem ContAt.sub (hf : ContAt f a) (hg : ContAt g a) : ContAt (subFun f g) a :=
  hf.add hg.neg

theorem ContAt.reciprocal (hg : ContAt g a) (m : g a ≠ 0) :
    ContAt (reciprocalFun g) ⟨a.val, a.property, m⟩ := by
  intro ε
  obtain ⟨p, r, hr⟩ := hg.separated m
  let A : Rad F := ⟨_, p⟩
  let B : Rad F := ⟨_, mag_strict m⟩
  obtain ⟨s, hs⟩ := hg (inverseTolerance ε A B)
  obtain ⟨δ, l, t⟩ := common_radius r s
  refine ⟨δ, fun x k => ?_⟩
  let y : Point D := ⟨x.val, nonzero_sub g x.property⟩
  exact reciprocal_close (A := A) (B := B) (nonzero_value g x) m
    (hr y (smaller_ball l k)).le le_rfl (hs y (smaller_ball t k))

theorem ContAt.quotient (hf : ContAt f a) (hg : ContAt g a) (m : g a ≠ 0) :
    ContAt (quotientFun f g) ⟨a.val, a.property, m⟩ :=
  (hf.restrict (nonzero_sub g) ⟨a.property, m⟩).mul (hg.reciprocal m)

theorem ContAt.compose_all {v : RFun E} (hf : ContAt f a) (k : ∀ x, f x ∈ E)
    (hv : ContAt v ⟨_, k a⟩) : ContAt (D := D) (fun x => v ⟨_, k x⟩) a := by
  intro ε
  obtain ⟨η, t⟩ := hv ε
  obtain ⟨δ, s⟩ := hf η
  exact ⟨δ, fun x b => t ⟨_, k x⟩ (s x b)⟩

theorem ContAt.compose {v : RFun E} (hf : ContAt f a) (k : f a ∈ E)
    (hv : ContAt v ⟨_, k⟩) : ContAt (composeFun v f) ⟨a.val, a.property, k⟩ :=
  (hf.restrict (effective_sub f E) ⟨a.property, k⟩).compose_all (inner_mem f E) hv

theorem Cont.add (hf : Cont f) (hg : Cont g) : Cont (addFun f g) :=
  fun a => (hf a).add (hg a)

theorem Cont.sub (hf : Cont f) (hg : Cont g) : Cont (subFun f g) :=
  fun a => (hf a).sub (hg a)

theorem Cont.scale (hf : Cont f) (c : El F) : Cont (scaleFun c f) :=
  fun a => (hf a).scale c

theorem Cont.mul (hf : Cont f) (hg : Cont g) : Cont (mulFun f g) :=
  fun a => (hf a).mul (hg a)

theorem Cont.absolute (hf : Cont f) : Cont (absFun f) := fun a => (hf a).absolute

theorem Cont.reciprocal (hg : Cont g) : Cont (reciprocalFun g) :=
  fun a => (hg ⟨_, nonzero_sub g a.property⟩).reciprocal (nonzero_value g a)

theorem Cont.quotient (hf : Cont f) (hg : Cont g) : Cont (quotientFun f g) :=
  (hf.restrict (nonzero_sub g)).mul hg.reciprocal

theorem Cont.compose {v : RFun E} (hf : Cont f) (hv : Cont v) : Cont (composeFun v f) :=
  fun a => (hf ⟨_, effective_sub f E a.property⟩).compose (inner_mem f E a) (hv _)

theorem Cont.compose_all {v : RFun E} (hf : Cont f) (hv : Cont v) (k : ∀ x, f x ∈ E) :
    Cont (D := D) (fun x => v ⟨_, k x⟩) := fun a => (hf a).compose_all k (hv _)

/-- El cociente 1/x en la recta excluye precisamente el origen. -/
theorem quotient_inclusion (F : OrderedFieldData.{u}) :
    nonzeroDomain (inclusion (Set.univ : Set (El F))) = ({0} : Set (El F))ᶜ ∧
    Cont (quotientFun (constFun Set.univ (1 : El F)) (inclusion Set.univ)) :=
  ⟨Set.ext fun x => mem_nonzero (g := inclusion Set.univ) (x := x) trivial,
    (continuous_const _ _).quotient (continuous_inclusion _)⟩

end

end TratadoAnalisis.Chapter17
