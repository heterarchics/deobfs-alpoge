module
public import Mathlib

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve

def lift_zmod_succ (p n : ℕ) (x : ZMod (p ^ n)) (d : ZMod p) : ZMod (p ^ (n + 1)) :=
  ((x.val + p ^ n * d.val : ℕ) : ZMod (p ^ (n + 1)))

theorem lift_val_lt {p n x d : ℕ} (hx : x < p ^ n) (hd : d < p) : x + p ^ n * d < p ^ (n + 1) := by
  calc x + p ^ n * d < p ^ n + p ^ n * d := by omega
    _ = p ^ n * (d + 1) := by ring
    _ ≤ p ^ n * p := Nat.mul_le_mul_left _ hd
    _ = p ^ (n + 1) := (pow_succ p n).symm

theorem lift_zmod_succ_val {p n : ℕ} [NeZero p] (x : ZMod (p ^ n)) (d : ZMod p) :
    (lift_zmod_succ p n x d).val = x.val + p ^ n * d.val := by
  unfold lift_zmod_succ
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lift_val_lt (ZMod.val_lt x) (ZMod.val_lt d))]

theorem lift_zmod_succ_reduce {p n : ℕ} [NeZero p] (x : ZMod (p ^ n)) (d : ZMod p) :
    (((lift_zmod_succ p n x d).val : ℕ) : ZMod (p ^ n)) = x := by
  rw [lift_zmod_succ_val, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

theorem lift_zmod_succ_injective {p n : ℕ} [NeZero p] :
    Function.Injective fun x_divides_polynomial_minus_constant_term : ZMod (p ^ n) × ZMod p => lift_zmod_succ p n x_divides_polynomial_minus_constant_term.1 x_divides_polynomial_minus_constant_term.2 := by
  rintro ⟨x, d⟩ ⟨x', d'⟩ h
  have boolean_component_weight := congrArg ZMod.val h
  simp only [lift_zmod_succ_val] at boolean_component_weight
  have hpn : 0 < p ^ n := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) n
  have h1 : x.val = x'.val := by
    have := congrArg (· % p ^ n) boolean_component_weight
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt x),
      Nat.mod_eq_of_lt (ZMod.val_lt x')] using this
  have h2 : d.val = d'.val := by
    have := congrArg (· / p ^ n) boolean_component_weight
    simpa [Nat.add_mul_div_left _ _ hpn, Nat.div_eq_of_lt (ZMod.val_lt x),
      Nat.div_eq_of_lt (ZMod.val_lt x')] using this
  rw [Prod.mk.injEq]
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem lift_zmod_succ_nat_cast {p n : ℕ} [NeZero p] (m : ℕ) :
    lift_zmod_succ p n (m : ZMod (p ^ n)) ((m / p ^ n : ℕ) : ZMod p) = (m : ZMod (p ^ (n + 1))) := by
  unfold lift_zmod_succ
  rw [ZMod.val_natCast, ZMod.val_natCast, ← Nat.mod_mul, ← pow_succ, ZMod.natCast_mod]

def modular_wrap (c : ℕ) [NeZero c] (m : ℕ) : Fin c := if h : m < c then ⟨m, h⟩ else 0

theorem modular_wrap_val {c : ℕ} [NeZero c] {m : ℕ} (h : m < c) : (modular_wrap c m).val = m := by
  simp [modular_wrap, h]

theorem decompose_int_mod {Q c : ℕ} [NeZero c] (hQ : 0 < Q) {L : ℤ} (h0 : 0 ≤ L) (h1 : L < (c * Q : ℕ)) :
    L % Q + Q * ((modular_wrap c (L.toNat / Q)).val : ℤ) = L := by
  have hm : L.toNat / Q < c := by
    rw [Nat.div_lt_iff_lt_mul hQ]
    generalize c * Q = K at h1
    omega
  rw [modular_wrap_val hm, Int.natCast_div, Int.toNat_of_nonneg h0]
  rw [Int.emod_def]
  ring

theorem decompose_zmod_val {Q c : ℕ} [NeZero c] [NeZero Q] {L : ℤ} (h0 : 0 ≤ L) (h1 : L < (c * Q : ℕ)) :
    (((L : ZMod Q).val : ℕ) : ℤ) + Q * ((modular_wrap c (L.toNat / Q)).val : ℤ) = L := by
  rw [ZMod.val_intCast]
  exact decompose_int_mod (Nat.pos_of_ne_zero (NeZero.ne Q)) h0 h1

theorem mul_val_cast_zmod_succ {p n : ℕ} [NeZero p] {y : ZMod (p ^ n)} {Y : ℤ} (hy : y = (Y : ZMod (p ^ n))) :
    ((p : ZMod (p ^ (n + 1))) * ((y.val : ℕ) : ZMod (p ^ (n + 1)))) = (((p : ℤ) * Y : ℤ) : ZMod (p ^ (n + 1))) := by
  have h1 : ((y.val : ℤ) : ZMod (p ^ n)) = (Y : ZMod (p ^ n)) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hy]
  rw [ZMod.intCast_eq_intCast_iff] at h1
  have h2 := Int.ModEq.mul_left' (c := (p : ℤ)) (Int.ModEq.symm (Int.ModEq.symm h1))
  have h3 : ((p : ℤ) * ((p ^ n : ℕ) : ℤ)) = ((p ^ (n + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [h3] at h2
  have h4 := (ZMod.intCast_eq_intCast_iff _ _ _).2 h2
  push_cast at h4 ⊢
  exact h4

theorem mul_lift_eq_cast {p n : ℕ} [NeZero p] {y : ZMod (p ^ n)} {Y : ℤ} (hy : y = (Y : ZMod (p ^ n)))
    (d : ZMod p) : (p : ZMod (p ^ (n + 1))) * lift_zmod_succ p n y d = (((p : ℤ) * Y : ℤ) : ZMod (p ^ (n + 1))) := by
  rw [← mul_val_cast_zmod_succ hy]
  unfold lift_zmod_succ
  have h : ((p : ZMod (p ^ (n + 1))) * ((p ^ n : ℕ) : ZMod (p ^ (n + 1)))) = 0 := by
    rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
  push_cast at h ⊢
  linear_combination ((d.val : ZMod (p ^ (n + 1)))) * h

theorem card_filter_val_bound {N : ℕ} [NeZero N] (K M : ℕ) :
    (Finset.univ.filter fun x : ZMod N => x.val < K ∨ M ≤ x.val).card ≤ K + (N - M) := by
  calc (Finset.univ.filter fun x : ZMod N => x.val < K ∨ M ≤ x.val).card
      ≤ (Finset.range K ∪ Finset.Ico M N).card := by
        apply Finset.card_le_card_of_injOn ZMod.val
        · intro x hx
          have hx' : x.val < K ∨ M ≤ x.val := by simpa using hx
          simp only [Finset.coe_union, Finset.coe_range, Finset.coe_Ico, Set.mem_union, Set.mem_Iio,
            Set.mem_Ico]
          have := ZMod.val_lt x
          omega
        · intro x _ y _ h
          exact ZMod.val_injective _ h
    _ ≤ (Finset.range K).card + (Finset.Ico M N).card := Finset.card_union_le _ _
    _ = K + (N - M) := by rw [Finset.card_range, Nat.card_Ico]

end additive_combinatorics_sieve
