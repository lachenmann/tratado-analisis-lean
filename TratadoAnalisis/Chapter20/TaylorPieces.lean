import TratadoAnalisis.Chapter20.Lagrange

/-! §20.8.1–6. Factoriales, cadenas diferenciales y sumas finitas de potencias trasladadas. -/

namespace TratadoAnalisis.Chapter20

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

theorem fac_unique (f : Nat → Nat) (z : f 0 = 1) (s : ∀ n, f (n+1) = (n+1) * f n) :
    f = fac := by
  funext n
  induction n with
  | zero => exact z
  | succ n ih => rw [s, ih, fac]

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

def facReal (F : OrderedFieldData.{u}) (n : Nat) := num F (fac n)

theorem fac_zero (F : OrderedFieldData.{u}) : facReal F 0 = 1 := num_one F

theorem fac_step (F : OrderedFieldData.{u}) (n : Nat) :
    facReal F (n+1) = num F (n+1) * facReal F n := num_mul F _ _

theorem fac_positive (F : OrderedFieldData.{u}) (n : Nat) : 0 < facReal F n := by
  induction n with
  | zero => rw [fac_zero]; exact pos_one F
  | succ n ih => rw [fac_step]; exact mul_pos_el (numeral_pos F n) ih

def invFac (F : OrderedFieldData.{u}) (n : Nat) := recip _ (ne_of_gt (fac_positive F n))

theorem invFac_pos (F : OrderedFieldData.{u}) (n : Nat) : 0 < invFac F n :=
  recip_pos (fac_positive F n)

theorem invFac_cancel (F : OrderedFieldData.{u}) (n : Nat) :
    invFac F n * facReal F n = 1 := inv_times _

theorem invFac_zero (F : OrderedFieldData.{u}) : invFac F 0 = 1 := by
  have t := invFac_cancel F 0
  rwa [fac_zero, times_one] at t

theorem invFac_step (F : OrderedFieldData.{u}) (n : Nat) :
    invFac F (n+1) * num F (n+1) = invFac F n := by
  apply times_cancel (ne_of_gt (fac_positive F n))
  rw [times_assoc, ← fac_step, invFac_cancel, invFac_cancel]

/-- Sólo se leen las entradas 0,…,n. Una familia dada en ese dominio finito
se prolonga por la última entrada mediante `extendChain`. -/
structure DiffChain (f : Nat → RFun (closedSegment a b)) (n : Nat) : Prop where
  cont : ∀ k, k ≤ n → Cont (f k)
  step : ∀ k, k < n → ∀ p : Point (closedSegment a b), p.val ∈ Chapter15.segment a b →
    Deriv (f k) p (f (k+1) p)

def extendChain {n : Nat} (f : (k : Nat) → k ≤ n → RFun D) (k : Nat) : RFun D :=
  if h : k ≤ n then f k h else f n le_rfl

theorem extendChain_value {n k : Nat} (f : (j : Nat) → j ≤ n → RFun D) (h : k ≤ n) :
    extendChain f k = f k h := dif_pos h

def nextChain (f : Nat → RFun D) (j : Nat) := f (j+1)

variable {n : Nat} {f : Nat → RFun (closedSegment a b)}

theorem DiffChain.next (h : DiffChain f (n+1)) : DiffChain (nextChain f) n :=
  ⟨fun _ t => h.cont _ (Nat.succ_le_succ t), fun _ t => h.step _ (Nat.succ_lt_succ t)⟩

theorem DiffChain.prev (h : DiffChain f (n+1)) : DiffChain f n :=
  ⟨fun k t => h.cont k (Nat.le.step t), fun k t => h.step k (Nat.le.step t)⟩

def shiftPower (D : Set (El F)) (a : El F) (n : Nat) : RFun D :=
  fun x => powers (x.val-a) n

def dividedPower (D : Set (El F)) (a : El F) (n : Nat) :=
  scaleFun (invFac F n) (shiftPower D a n)

def taylorPiece (E : Set (El F)) (f : Nat → RFun D) (p : Point D) (n : Nat) : RFun E :=
  fun x => sums (fun k => f k p * invFac F k * powers (x.val-p.val) k) n

def taylorPolynomial (f : Nat → RFun D) (p : Point D) (n : Nat) :=
  taylorPiece Set.univ f p n

def taylorCoeffs (f : Nat → RFun D) (p : Point D) (n : Nat) : Coeffs F n :=
  fun k _ => f k p * invFac F k

variable (g : Nat → RFun D) (p : Point D)

theorem taylor_polynomial_value (n : Nat) (x : Point (Set.univ : Set (El F))) :
    taylorPolynomial g p n x = polynomial (taylorCoeffs g p n) ⟨x.val - p.val, trivial⟩ := by
  suffices h : ∀ m, m ≤ n → taylorPiece Set.univ g p m x =
      polyPrefix Set.univ (taylorCoeffs g p n) m ⟨x.val - p.val, trivial⟩ from h n le_rfl
  intro m hm
  unfold taylorPiece polyPrefix
  induction m with
  | zero => rw [sums_zero, sums_zero, poly_term _ _ hm]; rfl
  | succ m ih =>
    rw [sums_step, sums_step, ih (Nat.le_of_succ_le hm), poly_term _ _ hm]
    rfl

theorem piece_zero (E : Set (El F)) : taylorPiece E g p 0 = constFun E (g 0 p) := by
  funext x
  unfold taylorPiece constFun
  rw [sums_zero, power_zero, invFac_zero, times_one, times_one]

theorem piece_step (E : Set (El F)) (n : Nat) :
    taylorPiece E g p (n+1) = addFun (taylorPiece E g p n)
      (scaleFun (g (n+1) p) (dividedPower E p.val (n+1))) := by
  funext x
  unfold taylorPiece addFun dividedPower scaleFun shiftPower
  rw [sums_step, times_assoc]

theorem divided_power_center (n : Nat) : dividedPower D p.val (n+1) p = 0 := by
  change invFac F (n+1) * powers (p.val-p.val) (n+1) = 0
  rw [sub_same, power_zero_base, times_zero]

theorem taylor_center (n : Nat) : taylorPiece D g p n p = g 0 p := by
  induction n with
  | zero => rw [piece_zero]; rfl
  | succ n ih =>
    rw [piece_step, addFun, scaleFun, divided_power_center, times_zero, plus_zero, ih]

theorem shift_cont (D : Set (El F)) (a : El F) (n : Nat) : Cont (shiftPower D a n) := by
  induction n with
  | zero => exact continuous_const D 1
  | succ n ih => exact ih.mul ((continuous_inclusion D).sub (continuous_const D a))

theorem piece_cont (E : Set (El F)) (n : Nat) : Cont (taylorPiece E g p n) := by
  induction n with
  | zero => rw [piece_zero]; exact continuous_const _ _
  | succ n ih =>
    rw [piece_step]
    exact ih.add (((shift_cont E p.val (n+1)).scale _).scale _)

variable (em : ∀ r : Prop, r ∨ ¬r)
include em

theorem shift_deriv (a : El F) (n : Nat) {q : Point E} (hq : q.val ∈ derived E) :
    Deriv (shiftPower E a (n+1)) q (num F (n+1) * powers (q.val-a) n) := by
  have hd : Deriv (subFun (inclusion E) (constFun E a)) q 1 := by
    have t := (deriv_inclusion q hq).sub em (deriv_const q hq a)
    rwa [minus_zero] at t
  induction n with
  | zero =>
    have t := (deriv_const q hq 1).mul em hd
    rw [zero_times, zero_plus, constFun, times_one] at t
    rw [num_one, power_zero, times_one]
    exact t
  | succ n ih =>
    have t := ih.mul em hd
    change Deriv (shiftPower E a (n+1+1)) q
      (num F (n+1) * powers (q.val-a) n * (q.val-a) + powers (q.val-a) (n+1) * 1) at t
    rw [num_add F (n+1) 1, num_one, plus_times, one_times]
    rw [times_one, times_assoc, ← power_step] at t
    exact t

theorem divided_power_deriv (a : El F) (n : Nat) {q : Point E} (hq : q.val ∈ derived E) :
    Deriv (dividedPower E a (n+1)) q (dividedPower E a n q) := by
  have t := (shift_deriv em a n hq).scale em (invFac F (n+1))
  rw [← times_assoc, invFac_step] at t
  exact t

theorem piece_deriv (n : Nat) {q : Point E} (hq : q.val ∈ derived E) :
    Deriv (taylorPiece E g p (n+1)) q (taylorPiece E (nextChain g) p n q) := by
  induction n with
  | zero =>
    rw [piece_step, piece_zero, piece_zero]
    have t := (deriv_const q hq (g 0 p)).add em
      ((divided_power_deriv em p.val 0 hq).scale em (g 1 p))
    rw [zero_plus, show dividedPower E p.val 0 q = 1 from by
      change invFac F 0 * powers _ 0 = 1
      rw [invFac_zero, power_zero, times_one], times_one] at t
    exact t
  | succ n ih =>
    rw [piece_step g p E (n+1), piece_step (nextChain g) p E n]
    exact ih.add em ((divided_power_deriv em p.val (n+1) hq).scale em _)

end

end TratadoAnalisis.Chapter20
