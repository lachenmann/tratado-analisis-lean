import TratadoAnalisis.Chapter23.Core

/-! §23.3. Paso de la continuidad al límite uniforme y versión local. -/

namespace TratadoAnalisis.Chapter23

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {D A B : Set (El F)}

variable {s : FunSeq D} {f : RFun D} {p : Point D}

theorem three_errors {a b c d ε : El F}
    (u : mag (b - a) < half (half ε)) (v : mag (b - c) < half (half ε))
    (w : mag (c - d) < half (half ε)) (e : 0 < ε) : mag (a - d) < ε := by
  rw [← sub_chain a c d, ← sub_chain a b c]
  exact error_add (error_add (by rw [dist_symm]; exact u) v) (lt_trans w (half_lt (half_pos e)))

theorem UniformLimit.contAt (h : UniformLimit s f) (k : ∀ n, ContAt (s n) p) :
    ContAt f p := by
  intro ε
  obtain ⟨N, hN⟩ := h _ (half_pos (half_pos ε.property))
  obtain ⟨r, hr⟩ := k N (halfRadius (halfRadius ε))
  exact ⟨r, fun x hx => three_errors (hN N le_rfl x) (hr x hx) (hN N le_rfl p) ε.property⟩

theorem UniformLimit.cont (h : UniformLimit s f) (k : ∀ n, Cont (s n)) : Cont f :=
  fun p => h.contAt fun n => k n p

theorem local_uniform_contAt (r : Rad F) (k : ∀ n, ContAt (s n) p)
    (h : UniformLimit (restrictSeq s (Set.inter_subset_left (t := ball p.val r)))
      (restrictFun f Set.inter_subset_left)) : ContAt f p := by
  have hp : p.val ∈ D ∩ ball p.val r := ⟨p.property, center _ _⟩
  have t := h.contAt (p := ⟨_, hp⟩) (fun n => (k n).restrict _ hp)
  intro ε
  obtain ⟨δ, hδ⟩ := t ε
  obtain ⟨η, a, b⟩ := common_radius r δ
  exact ⟨η, fun x hx => hδ ⟨_, x.property, smaller_ball a hx⟩ (smaller_ball b hx)⟩

theorem UniformLimit.uniform (h : UniformLimit s f) (k : ∀ n, Uniform (s n)) : Uniform f := by
  intro ε
  obtain ⟨N, hN⟩ := h _ (half_pos (half_pos ε.property))
  obtain ⟨r, hr⟩ := k N (halfRadius (halfRadius ε))
  exact ⟨r, fun x y hx => three_errors (hN N le_rfl x) (hr x y hx)
    (hN N le_rfl y) ε.property⟩

end

end TratadoAnalisis.Chapter23
