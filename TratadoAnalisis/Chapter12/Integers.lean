import TratadoAnalisis.Chapter12.Calculus
import TratadoAnalisis.Abstract.NumeralArithmetic

/-! §12.1. Los dos índices naturales se usan sólo en la demostración de las
ecuaciones del grafo. La función inducida tiene dominio integersTA. -/

namespace TratadoAnalisis.Chapter12

universe u

open Dedekind.FieldPredicates AbstractCompleteness.Manual0008
open AbstractCompleteness.Density0009 AbstractCompleteness.Chapter04Completion
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Integers.Construction Integers.Operations Integers.Multiplication Integers.Algebra
open Integers.Order AbstractCompleteness.NumeralArithmetic
open Foundations.FunctionInverse Foundations.FunctionImage

noncomputable section

variable (F : OrderedFieldData.{u})

def num (n : Nat) : El F :=
  out F _ ((numeral_graph_isFunc F.laws).2 _ (natEncode_mem_omegaTA n))

theorem num_spec (n : Nat) :
    NumeralValue F.S F.z F.o F.plus (natEncode n) (num F n).val :=
  (output_spec ((numeral_graph_isFunc F.laws).2 _ (natEncode_mem_omegaTA n))).2

theorem num_zero : num F 0 = 0 := El.ext (numeral_zero F.laws (num_spec F 0))
theorem num_one : num F 1 = 1 :=
  El.ext (numeral_unique F.laws (natEncode_mem_omegaTA 1) (num_spec F 1) (numeral_one F.laws))

theorem num_add (a b : Nat) : num F (a + b) = num F a + num F b :=
  Eq.symm (plus_eq (numeral_add_codes F.laws a b (num_spec F a) (num_spec F b) (num_spec F _)))

theorem num_mul (a b : Nat) : num F (a * b) = num F a * num F b :=
  Eq.symm (times_eq (numeral_mul_codes F.laws a b (num_spec F a) (num_spec F b) (num_spec F _)))

theorem num_le (a b : Nat) : a ≤ b ↔ num F a ≤ num F b :=
  (NatLETA_natEncode_iff a b).symm.trans (numeral_order_iff F.laws
    (natEncode_mem_omegaTA a) (natEncode_mem_omegaTA b) (num_spec F a) (num_spec F b))

def natPair (t : Nat × Nat) : ZFSet.{u} := ZFSet.pair (natEncode t.1) (natEncode t.2)
def difference (t : Nat × Nat) := num F t.1 - num F t.2

def theta := descend intDomain natPair (difference F)

theorem theta_isFunction : IsFunctionTriple intDomain F.S (theta F) := by
  apply descend_isFunction
  · intro p hp
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_intDomain_iff.mp hp
    obtain ⟨m, rfl⟩ := exists_natEncode_eq_of_mem ha
    obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hb
    exact ⟨(m, n), rfl⟩
  · rintro ⟨m, n⟩ ⟨p, q⟩ e
    obtain ⟨a, b⟩ := ZFSet.pair_injective e
    have h : m = p := natEncode_injective a
    have k : n = q := natEncode_injective b
    rw [h, k]

theorem theta_value (a b : Nat) :
    FunctionValue intDomain F.S (theta F) (natPair (a, b)) (num F a - num F b).val :=
  descend_value (p := natPair) (f := difference F) (a, b)
    (mem_cartesianProductFoundational.mpr ⟨natEncode_mem_omegaTA a, natEncode_mem_omegaTA b⟩)

/-- §12.1.1 en el dominio original, dados los valores del grafo numeral. -/
theorem theta_numerals {m n : ZFSet.{u}} (hm : m ∈ omegaTA) (hn : n ∈ omegaTA)
    {x y : El F} (hx : NumeralValue F.S F.z F.o F.plus m x.val)
    (hy : NumeralValue F.S F.z F.o F.plus n y.val) :
    FunctionValue intDomain F.S (theta F) (ZFSet.pair m n) (x - y).val := by
  obtain ⟨a, rfl⟩ := exists_natEncode_eq_of_mem hm
  obtain ⟨b, rfl⟩ := exists_natEncode_eq_of_mem hn
  have ex : x = num F a := El.ext (numeral_unique F.laws hm hx (num_spec F a))
  have ey : y = num F b := El.ext (numeral_unique F.laws hn hy (num_spec F b))
  rw [ex, ey]
  exact theta_value F a b

theorem difference_le (a b c d : Nat) :
    IntLE (intClass (natPair.{u} (a, b))) (intClass (natPair (c, d))) ↔
      num F a - num F b ≤ num F c - num F d := by
  rw [minus_le, ← num_add, ← num_add, ← num_le]
  exact TA_PRO_00048_intLE_natEncode_classes_iff a b c d

theorem integer_congr (s t : Nat × Nat)
    (e : intClass (natPair.{u} s) = intClass (natPair t)) : difference F s = difference F t := by
  have h : intClass (natPair s) ∈ integersTA := intClass_mem_integersTA
    (mem_cartesianProductFoundational.mpr ⟨natEncode_mem_omegaTA _, natEncode_mem_omegaTA _⟩)
  exact le_antisymm ((difference_le F s.1 s.2 t.1 t.2).mp (by rw [← e]; exact intLE_refl h))
    ((difference_le F t.1 t.2 s.1 s.2).mp (by rw [← e]; exact intLE_refl h))

theorem theta_invariant {s t : Nat × Nat} (h : intRel (natPair.{u} s) (natPair t)) :
    difference F s = difference F t :=
  integer_congr F s t ((TA_PRO_00038_natEncode_class_eq_iff _ _ _ _).mpr
    ((intRel_natEncode_iff _ _ _ _).mp h))

def integerCopy := descend integersTA (fun t => intClass (natPair t)) (difference F)

theorem integer_isFunction : IsFunctionTriple integersTA F.S (integerCopy F) := by
  refine descend_isFunction ?_ (integer_congr F)
  intro x hx
  obtain ⟨a, b, rfl⟩ := exists_natEncode_intClass_of_mem hx
  exact ⟨(a, b), rfl⟩

/-- §12.1.3. Ecuación de descenso en cualquier par del dominio conjuntista. -/
theorem integer_factor {p y : ZFSet.{u}} (hp : p ∈ intDomain) :
    FunctionValue intDomain F.S (theta F) p y ↔
      FunctionValue integersTA F.S (integerCopy F) (intClass p) y := by
  have hc := intClass_mem_integersTA hp
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_intDomain_iff.mp hp
  obtain ⟨m, rfl⟩ := exists_natEncode_eq_of_mem ha
  obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hb
  exact common_value (theta_isFunction F) (integer_isFunction F) (theta_value F m n)
    (descend_value (p := fun t => intClass (natPair t)) (f := difference F) (m, n) hc)

theorem theta_respects {p q y : ZFSet.{u}} (hp : p ∈ intDomain) (hq : q ∈ intDomain)
    (h : intRel p q) :
    FunctionValue intDomain F.S (theta F) p y ↔ FunctionValue intDomain F.S (theta F) q y := by
  rw [integer_factor F hp, integer_factor F hq, (TA_PRO_00038_intClass_eq_iff hp hq).mpr h]

theorem integer_unique {g : ZFSet.{u}} (hg : IsFunctionTriple integersTA F.S g)
    (h : ∀ m n, FunctionValue integersTA F.S g (intClass (natPair (m, n)))
      (num F m - num F n).val) : g = integerCopy F :=
  descend_unique (integer_isFunction F) hg (fun t => h t.1 t.2)

def integer {x : ZFSet.{u}} (hx : x ∈ integersTA) : El F :=
  readValue (integer_isFunction F) hx

theorem integer_spec {x : ZFSet.{u}} (hx : x ∈ integersTA) :
    FunctionValue integersTA F.S (integerCopy F) x (integer F hx).val :=
  read_spec (F := F) (integer_isFunction F) hx

theorem integer_code {a b : Nat}
    (hx : intClass (ZFSet.pair (natEncode a) (natEncode b)) ∈ integersTA) :
    integer F hx = num F a - num F b :=
  read_eq (integer_isFunction F) hx
    (descend_value (p := fun t => intClass (natPair t)) (f := difference F) (a, b) hx)

theorem integer_zero : integer F intZero_mem_integersTA = 0 := by
  unfold intZero
  rw [integer_code F (a := 0) (b := 0), num_zero, minus_zero]

theorem integer_one : integer F intOne_mem_integersTA = 1 := by
  unfold intOne
  rw [integer_code F (a := 1) (b := 0), num_zero, minus_zero, num_one]

theorem integer_nat {n z : ZFSet.{u}} (hn : n ∈ omegaTA) (hz : z ∈ integersTA)
    (h : ZFSet.pair n z ∈ intEmbedGraph) :
    NumeralValue F.S F.z F.o F.plus n (integer F hz).val := by
  obtain ⟨m, rfl⟩ := exists_natEncode_eq_of_mem hn
  obtain rfl := intEmbedGraph_natEncode_value_iff.mp h
  rw [integer_code, num_zero, minus_zero]
  exact num_spec F m

variable {x y z : ZFSet.{u}}

theorem integer_add (hx : x ∈ integersTA) (hy : y ∈ integersTA) (hz : z ∈ integersTA)
    (h : IntAdd x y z) : integer F hz = integer F hx + integer F hy := by
  obtain ⟨a, b, rfl⟩ := exists_natEncode_intClass_of_mem hx
  obtain ⟨c, d, rfl⟩ := exists_natEncode_intClass_of_mem hy
  obtain rfl := intAddGraph_natEncode_classes_value_iff.mp h
  rw [integer_code, integer_code, integer_code, num_add, num_add, minus_sum]

theorem integer_neg (hx : x ∈ integersTA) (hy : y ∈ integersTA)
    (h : IntNeg x y) : integer F hy = -integer F hx := by
  obtain ⟨a, b, rfl⟩ := exists_natEncode_intClass_of_mem hx
  obtain rfl := intNegGraph_natEncode_class_value_iff.mp h
  apply neg_eq
  rw [integer_code, integer_code, minus_sum, plus_comm (num F b)]
  exact plus_neg _

theorem integer_mul (hx : x ∈ integersTA) (hy : y ∈ integersTA) (hz : z ∈ integersTA)
    (h : IntMul x y z) : integer F hz = integer F hx * integer F hy := by
  obtain ⟨a, b, rfl⟩ := exists_natEncode_intClass_of_mem hx
  obtain ⟨c, d, rfl⟩ := exists_natEncode_intClass_of_mem hy
  obtain rfl := intMulGraph_natEncode_classes_value_iff.mp h
  rw [integer_code, integer_code, integer_code, num_add, num_add, num_mul, num_mul,
    num_mul, num_mul, minus_mul]

theorem integer_le (hx : x ∈ integersTA) (hy : y ∈ integersTA) :
    IntLE x y ↔ integer F hx ≤ integer F hy := by
  obtain ⟨a, b, rfl⟩ := exists_natEncode_intClass_of_mem hx
  obtain ⟨c, d, rfl⟩ := exists_natEncode_intClass_of_mem hy
  rw [integer_code, integer_code]
  exact difference_le F a b c d

theorem integer_inj (hx : x ∈ integersTA) (hy : y ∈ integersTA)
    (e : integer F hx = integer F hy) : x = y :=
  intLE_antisymm hx hy ((integer_le F hx hy).mpr (le_of_eq e))
    ((integer_le F hy hx).mpr (le_of_eq e.symm))

theorem integer_injective : InjectiveTriple integersTA F.S (integerCopy F) := by
  refine ⟨integer_isFunction F, ?_⟩
  intro a b v ha hb
  have hf := integer_isFunction F
  have hm := TA_PRO_00014_mem_functionSpace_iff.mpr hf
  have ax := value_domain hf ha
  have bx := value_domain hf hb
  exact integer_inj F ax bx (El.ext ((functionValue_unique hm ax (integer_spec F ax) ha).trans
    (functionValue_unique hm bx hb (integer_spec F bx))))

theorem integer_lt (hx : x ∈ integersTA) (hy : y ∈ integersTA) :
    StrictFromLeManual IntLE x y ↔ integer F hx < integer F hy := by
  refine ⟨fun h => lt_of_le_of_ne ((integer_le F hx hy).mp h.1)
    (fun e => h.2 (integer_inj F hx hy e)), fun h => ⟨(integer_le F hx hy).mpr h.le, ?_⟩⟩
  rintro rfl
  exact (ne_of_lt h) rfl

abbrev prime := PrimeSubfieldCoreManual F.S F.z F.o F.plus F.times

theorem prime_field : IsSubfieldRelationalManual F.S (prime F) F.z F.o F.plus F.times :=
  primeSubfieldCore_isSubfield_manual _ _ _ _ _ F.laws.1

theorem integer_prime (hx : x ∈ integersTA) : (integer F hx).val ∈ prime F := by
  obtain ⟨a, b, rfl⟩ := exists_natEncode_intClass_of_mem hx
  rw [integer_code]
  have mem (n : Nat) : (num F n).val ∈ prime F :=
    TA_COR_00011_numerals_in_prime_manual _ _ _ _ _ F.laws.1 _ _
      (natEncode_mem_omegaTA n) (num_spec F n)
  obtain ⟨_, sub, _, _, add, _, neg, _⟩ := prime_field F
  obtain ⟨nb, hnb, hn, _⟩ := neg _ (mem b)
  have en := (opp_unique (num F b)).unique ⟨sub hnb, hn⟩
    ⟨(-num F b).mem, (output_spec (opp_unique (num F b))).2⟩
  obtain ⟨v, hv, hs⟩ := add _ _ (mem a) hnb
  have e : (num F a - num F b).val = v := (F.laws.1.1.1 _ (num F a).mem _ (-num F b).mem).unique
    ⟨(num F a - num F b).mem, plus_spec (num F a) (-num F b)⟩ ⟨sub hv, en ▸ hs⟩
  exact e.symm ▸ hv

theorem integer_image_subset_prime :
    functionImage integersTA F.S (integerCopy F) integersTA ⊆ prime F := by
  intro y hy
  obtain ⟨_, a, ha, h⟩ := mem_functionImage_iff.mp hy
  have e := functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr (integer_isFunction F))
    ha h (integer_spec F ha)
  exact e.symm ▸ integer_prime F ha

end

end TratadoAnalisis.Chapter12
