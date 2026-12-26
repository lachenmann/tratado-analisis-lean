import TratadoAnalisis.Chapter16.Graphs

/-! §16.4. Preimagen efectiva, control del centro y criterio exacto de composición. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

open Foundations.FunctionImage Foundations.FunctionTriple Foundations.FunctionSpace
open Foundations.FunctionComposition

variable {E : Set (El F)} {f : RFun D} {g : RFun E}

/-- El dominio efectivo depende de la función interior y del dominio exterior. -/
def effective (f : RFun D) (E : Set (El F)) : Set (El F) :=
  {x | ∃ hx : x ∈ D, f ⟨x, hx⟩ ∈ E}

theorem effective_sub (f : RFun D) (E : Set (El F)) : effective f E ⊆ D :=
  fun _ h => h.elim fun k _ => k

theorem effective_preimage (f : RFun D) (E : Set (El F)) :
    encode (effective f E) = functionPreimage (encode D) F.S (funTriple f) (encode E) := by
  apply ZFSet.ext
  intro u
  constructor
  · intro h
    obtain ⟨x, ⟨hx, k⟩, rfl⟩ := (ZFSet.mem_sep.mp h).2
    exact mem_functionPreimage_iff.mpr ⟨mem_encode.mpr hx, _, mem_encode.mpr k,
      funTriple_value f ⟨x, hx⟩⟩
  · intro h
    obtain ⟨hu, v, hv, t⟩ := mem_functionPreimage_iff.mp h
    obtain ⟨x, rfl⟩ := arguments_cover D u hu
    rw [functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr (funTriple_function f))
      (argument_mem x) t (funTriple_value f x)] at hv
    exact (mem_encode (x := x.val)).mpr ⟨x.property, mem_encode.mp hv⟩

def innerFun (f : RFun D) (E : Set (El F)) : RFun (effective f E) :=
  restrictFun f (effective_sub f E)

theorem inner_mem (f : RFun D) (E : Set (El F)) (x : Point (effective f E)) :
    innerFun f E x ∈ E := x.property.elim fun _ h => h

def composeFun (g : RFun E) (f : RFun D) : RFun (effective f E) :=
  fun x => g ⟨_, inner_mem f E x⟩

def innerTriple (f : RFun D) (E : Set (El F)) :=
  intoPart (encode (effective f E)) argument (innerFun f E) E

theorem inner_typed (f : RFun D) (E : Set (El F)) :
    IsFunctionTriple (encode (effective f E)) (encode E) (innerTriple f E) :=
  intoPart_function (funTriple_function _) (inner_mem f E)

theorem compose_triple (g : RFun E) (f : RFun D) :
    funTriple (composeFun g f) = composeTriple (encode (effective f E)) (encode E) F.S
      (funTriple g) (innerTriple f E) := by
  symm
  apply descend_unique (funTriple_function _) (composeTriple_isFunction (inner_typed f E)
    (funTriple_function g))
  intro x
  exact (composeTriple_value_iff (argument_mem x) (funTriple_function g)).mpr
    ⟨_, mem_encode.mpr (inner_mem f E x), intoPart_value x (argument_mem x),
      funTriple_value g ⟨_, inner_mem f E x⟩⟩

/-- Coincidencia del valor y el límite en un centro que pertenece al dominio exterior. -/
def CenterValue (g : RFun E) (b M : El F) := ∃ hb : b ∈ E, g ⟨b, hb⟩ = M

def FullControl (g : RFun E) (b M : El F) :=
  ∀ ε : Rad F, ∃ η : Rad F, ∀ y : Point E, y.val ∈ ball b η → g y ∈ ball M ε

theorem full_of_center (hg : HasLimit g b M) (em : ∀ p : Prop, p ∨ ¬p)
    (k : b ∉ E ∨ CenterValue g b M) : FullControl g b M := by
  intro ε
  obtain ⟨η, t⟩ := hg.2 ε
  refine ⟨η, fun y hy => ?_⟩
  rcases em (y.val = b) with e | e
  · rcases k with p | ⟨hb, p⟩
    · exact (p (e ▸ y.property)).elim
    · have eq : y = (⟨b, hb⟩ : Point E) := Subtype.ext e
      rw [eq, p]
      exact center _ _
  · exact t y e hy

theorem center_iff (em : ∀ p : Prop, p ∨ ¬p) (hg : HasLimit g b M) :
    (b ∉ E ∨ CenterValue g b M) ↔ FullControl g b M := by
  refine ⟨full_of_center hg em, fun h => ?_⟩
  rcases em (b ∈ E) with hb | hb
  · right
    refine ⟨hb, recover_prop em fun ne => ?_⟩
    obtain ⟨η, t⟩ := h ⟨_, dist_pos ne⟩
    exact lt_irrefl (mag (g ⟨b, hb⟩ - M)) (t ⟨b, hb⟩ (center b η))
  · exact Or.inl hb

def Avoids (f : RFun D) (a b : El F) := Near D a (fun x => f x ≠ b)

theorem compose_avoiding (hf : HasLimit (innerFun f E) a b) (hg : HasLimit g b M)
    (k : Avoids (innerFun f E) a b) :
    HasLimit (composeFun g f) a M := by
  refine ⟨hf.1, fun ε => ?_⟩
  obtain ⟨η, t⟩ := hg.2 ε
  exact ((hf.2 η).and k).mono fun x p => t ⟨_, inner_mem f E x⟩ p.2 p.1

theorem compose_center (em : ∀ p : Prop, p ∨ ¬p) (hf : HasLimit (innerFun f E) a b)
    (hg : HasLimit g b M) (k : CenterValue g b M) :
    HasLimit (composeFun g f) a M := by
  refine ⟨hf.1, fun ε => ?_⟩
  obtain ⟨η, t⟩ := full_of_center hg em (Or.inr k) ε
  exact (hf.2 η).mono fun x hx => t ⟨_, inner_mem f E x⟩ hx

theorem avoid_of_mismatch (h : HasLimit (composeFun g f) a M) (hb : b ∈ E)
    (k : g ⟨b, hb⟩ ≠ M) : Avoids (innerFun f E) a b := by
  apply (h.2 ⟨_, dist_pos k⟩).mono
  intro x hx e
  have t : (⟨_, inner_mem f E x⟩ : Point E) = ⟨b, hb⟩ := Subtype.ext e
  unfold composeFun at hx
  rw [t] at hx
  exact lt_irrefl (mag (g ⟨b, hb⟩ - M)) hx

theorem mismatch_iff (hf : HasLimit (innerFun f E) a b) (hg : HasLimit g b M)
    (hb : b ∈ E) (k : g ⟨b, hb⟩ ≠ M) :
    HasLimit (composeFun g f) a M ↔ Avoids (innerFun f E) a b :=
  ⟨fun h => avoid_of_mismatch h hb k, compose_avoiding hf hg⟩

theorem composition_iff (em : ∀ p : Prop, p ∨ ¬p) (hf : HasLimit (innerFun f E) a b)
    (hg : HasLimit g b M) :
    HasLimit (composeFun g f) a M ↔ Avoids (innerFun f E) a b ∨ CenterValue g b M := by
  refine ⟨fun h => ?_, fun k => k.elim (compose_avoiding hf hg) (compose_center em hf hg)⟩
  rcases em (b ∈ E) with hb | hb
  · rcases em (g ⟨b, hb⟩ = M) with t | t
    · exact Or.inr ⟨hb, t⟩
    · exact Or.inl (avoid_of_mismatch h hb t)
  · exact Or.inl ⟨unitRad F, fun x _ _ e => hb (e ▸ inner_mem f E x)⟩

end

end TratadoAnalisis.Chapter16
