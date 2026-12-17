module
public import Proofs.power_basis_height_bound

public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition

private lemma poly_exp_bound_quotient_norm_decomposition (t e : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ((t : ℝ) * x) ^ e ≤ ((t ^ e + e : ℕ) : ℝ) * x ^ (t ^ e + e) := by
  rw [mul_pow]
  gcongr
  · push_cast
    linarith [show (0 : ℝ) ≤ e from e.cast_nonneg]
  · omega

private lemma power_dominance_lemma {n x y : ℝ} {k a : ℕ} (hn : n ≤ y) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 1 ≤ y) (hka : k < a) : n * x ^ k ≤ y ^ a :=
  calc n * x ^ k ≤ y * y ^ k := by gcongr
    _ = y ^ (k + 1) := by ring
    _ ≤ y ^ a := pow_le_pow_right₀ hy hka

theorem uniform_polynomial_bound_main_result : uniform_polynomial_bound_existence_quotient_norm_decomposition := by
  intro d m obtain_pair_2 c'
  set a := obtain_pair_2 + c' + 1
  set b := (a + 1) * (d + 1)
  set e := d + 2 * a + b + 3
  set t := 10 + obtain_pair_2 + c' + m
  refine ⟨t ^ e + e, fun D hD κ C' h_kappa_ge_one hκ spectrum_map_comp hC => ?_⟩
  set x : ℝ := (D : ℝ)
  have hx : 1 ≤ x := Nat.one_le_cast.mpr hD
  set y : ℝ := t * x
  have ht : (10 + obtain_pair_2 + c' + m : ℝ) ≤ y := by
    have : ((10 + obtain_pair_2 + c' + m : ℕ) : ℝ) * 1 ≤ t * x := by gcongr
    push_cast at this
    linarith
  have h_card_bound_17 : (obtain_pair_2 : ℝ) ≤ y := by linarith [(c' : ℕ).cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hc' : (c' : ℝ) ≤ y := by linarith [obtain_pair_2.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hm : (m : ℝ) ≤ y := by linarith [obtain_pair_2.cast_nonneg (α := ℝ), c'.cast_nonneg (α := ℝ)]
  have h_y_pow_bound : 10 ≤ y := by linarith [obtain_pair_2.cast_nonneg (α := ℝ), c'.cast_nonneg (α := ℝ)]
  have hy : 1 ≤ y := by linarith
  have hxy : x ≤ y := by
    have : 1 * x ≤ t * x := by gcongr; push_cast [t]; linarith
    linarith
  have h_pair_component : κ ≤ y ^ a := hκ.trans (power_dominance_lemma h_card_bound_17 (by linarith) hxy hy (by omega))
  have h_extend_poly_y : C' ≤ y ^ a := hC.trans (power_dominance_lemma hc' (by linarith) hxy hy (by omega))
  set Q : ℕ := ⌈8 * κ⌉₊ ^ d
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by
    have : 0 < ⌈8 * κ⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
    exact_mod_cast Nat.one_le_pow _ _ this
  have q_in_witt_ideal : (Q : ℝ) ≤ y ^ ((a + 1) * d) := by
    have hceil : (⌈8 * κ⌉₊ : ℝ) ≤ y ^ (a + 1) :=
      calc (⌈8 * κ⌉₊ : ℝ) ≤ 9 * κ := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 8 * κ)]
        _ ≤ y * y ^ a := by gcongr; linarith
        _ = y ^ (a + 1) := by ring
    rw [pow_mul]
    push_cast [Q]
    gcongr
  have hW : 2 + 8 * Q * κ ≤ y ^ b :=
    calc 2 + 8 * Q * κ ≤ 10 * Q * κ := by nlinarith
      _ ≤ y * y ^ ((a + 1) * d) * y ^ a := by gcongr
      _ = y ^ b := by ring
  have h2 : (2 : ℝ) ^ d * x ≤ y ^ (d + 1) :=
    calc (2 : ℝ) ^ d * x ≤ y ^ d * y := by gcongr; linarith
      _ = y ^ (d + 1) := by ring
  have hy1 : ∀ k : ℕ, (1 : ℝ) ≤ y ^ k := fun k => one_le_pow₀ hy
  have valuation_compat_4 : 0 ≤ C' := by linarith
  have h_w_nonneg : 0 ≤ 2 + 8 * (Q : ℝ) * κ := by positivity
  have h_aux_7 := poly_exp_bound_quotient_norm_decomposition t e hx
  constructor
  · calc (2 : ℝ) ^ d * x * (1 + m * C' * ((2 + 8 * Q * κ) * C'))
        ≤ y ^ (d + 1) * (y ^ (2 * a + b + 1) + y ^ (2 * a + b + 1)) := by
          gcongr
          · exact hy1 _
          · calc (m : ℝ) * C' * ((2 + 8 * Q * κ) * C') ≤ y * y ^ a * (y ^ b * y ^ a) := by gcongr
              _ = y ^ (2 * a + b + 1) := by ring
      _ ≤ y ^ (d + 1) * (y * y ^ (2 * a + b + 1)) := by rw [← two_mul]; gcongr; linarith
      _ = y ^ e := by ring
      _ ≤ _ := h_aux_7
  · calc (2 : ℝ) ^ d * x * (c' * x ^ c') ≤ y ^ (d + 1) * y ^ a := by
          gcongr
          exact power_dominance_lemma hc' (by linarith) hxy hy (by omega)
      _ = y ^ (d + 1 + a) := by ring
      _ ≤ y ^ e := pow_le_pow_right₀ hy (by omega)
      _ ≤ _ := h_aux_7

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition
