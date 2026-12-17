module
public import Proofs.iterated_growth_bounds

@[expose] public section

noncomputable section

open bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition

private lemma power_bound_by_shifted_exponent (t e : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ((t : ℝ) * x) ^ e ≤ ((t ^ e + e : ℕ) : ℝ) * x ^ (t ^ e + e) := by
  rw [mul_pow]
  gcongr
  · push_cast
    linarith [show (0 : ℝ) ≤ e from e.cast_nonneg]
  · omega

private lemma monotone_power_bound_quotient_norm_decomposition {n x y : ℝ} {k a : ℕ} (hn : n ≤ y) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 1 ≤ y) (hka : k < a) : n * x ^ k ≤ y ^ a :=
  calc n * x ^ k ≤ y * y ^ k := by gcongr
    _ = y ^ (k + 1) := by ring
    _ ≤ y ^ a := pow_le_pow_right₀ hy hka

private def monodromy_exponent_at_index (d obtain_pair c' : ℕ) : ℕ :=
  d + 2 * (obtain_pair + c' + 1) + (obtain_pair + c' + 1 + 1) * (d + 1) + 3

private def growth_bound_value (d m obtain_pair c' : ℕ) : ℕ :=
  (10 + obtain_pair + c' + m) ^ monodromy_exponent_at_index d obtain_pair c' + monodromy_exponent_at_index d obtain_pair c'

private lemma growth_bound_dominates_expressions {d m obtain_pair c' D : ℕ} {κ C' : ℝ} (hD : 1 ≤ D) (h_kappa_ge_one : 1 ≤ κ)
    (hκ : κ ≤ obtain_pair * (D : ℝ) ^ obtain_pair) (spectrum_map_comp : 1 ≤ C') (hC : C' ≤ c' * (D : ℝ) ^ c') :
    (2 ^ d * D : ℝ) * (1 + m * C' * ((2 + 8 * (⌈8 * κ⌉₊ ^ d : ℕ) * κ) * C')) ≤
        (growth_bound_value d m obtain_pair c' : ℕ) * (D : ℝ) ^ growth_bound_value d m obtain_pair c' ∧
      (2 ^ d * D : ℝ) * (c' * (D : ℝ) ^ c') ≤
        (growth_bound_value d m obtain_pair c' : ℕ) * (D : ℝ) ^ growth_bound_value d m obtain_pair c' := by
  set a := obtain_pair + c' + 1
  set b := (a + 1) * (d + 1)
  set e := d + 2 * a + b + 3 with he
  set t := 10 + obtain_pair + c' + m
  have hc : growth_bound_value d m obtain_pair c' = t ^ e + e := rfl
  rw [hc]
  set x : ℝ := (D : ℝ)
  have hx : 1 ≤ x := Nat.one_le_cast.mpr hD
  set y : ℝ := t * x
  have ht : (10 + obtain_pair + c' + m : ℝ) ≤ y := by
    have : ((10 + obtain_pair + c' + m : ℕ) : ℝ) * 1 ≤ t * x := by gcongr
    push_cast at this
    linarith
  have h_card_bound_14 : (obtain_pair : ℝ) ≤ y := by linarith [(c' : ℕ).cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hc' : (c' : ℝ) ≤ y := by linarith [obtain_pair.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hm : (m : ℝ) ≤ y := by linarith [obtain_pair.cast_nonneg (α := ℝ), c'.cast_nonneg (α := ℝ)]
  have h_y_pow_bound : 10 ≤ y := by linarith [obtain_pair.cast_nonneg (α := ℝ), c'.cast_nonneg (α := ℝ)]
  have hy : 1 ≤ y := by linarith
  have hxy : x ≤ y := by
    have : 1 * x ≤ t * x := by gcongr; push_cast [t]; linarith
    linarith
  have h_pair_component : κ ≤ y ^ a := hκ.trans (monotone_power_bound_quotient_norm_decomposition h_card_bound_14 (by linarith) hxy hy (by omega))
  have h_extend_poly_y : C' ≤ y ^ a := hC.trans (monotone_power_bound_quotient_norm_decomposition hc' (by linarith) hxy hy (by omega))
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
  have valuation_compat_3 : 0 ≤ C' := by linarith
  have h_w_nonneg : 0 ≤ 2 + 8 * (Q : ℝ) * κ := by positivity
  have h_aux_6 := power_bound_by_shifted_exponent t e hx
  constructor
  · calc (2 : ℝ) ^ d * x * (1 + m * C' * ((2 + 8 * Q * κ) * C'))
        ≤ y ^ (d + 1) * (y ^ (2 * a + b + 1) + y ^ (2 * a + b + 1)) := by
          gcongr
          · exact hy1 _
          · calc (m : ℝ) * C' * ((2 + 8 * Q * κ) * C') ≤ y * y ^ a * (y ^ b * y ^ a) := by gcongr
              _ = y ^ (2 * a + b + 1) := by ring
      _ ≤ y ^ (d + 1) * (y * y ^ (2 * a + b + 1)) := by rw [← two_mul]; gcongr; linarith
      _ = y ^ e := by ring
      _ ≤ _ := h_aux_6
  · calc (2 : ℝ) ^ d * x * (c' * x ^ c') ≤ y ^ (d + 1) * y ^ a := by
          gcongr
          exact monotone_power_bound_quotient_norm_decomposition hc' (by linarith) hxy hy (by omega)
      _ = y ^ (d + 1 + a) := by ring
      _ ≤ y ^ e := pow_le_pow_right₀ hy (by omega)
      _ ≤ _ := h_aux_6

private lemma growth_bound_iterated_below {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b d m obtain_pair c' : ℕ} (hd : d ≤ G^[i] b)
    (hm : m ≤ G^[i] b) (h_card_bound_14 : obtain_pair ≤ G^[i] b) (hc' : c' ≤ G^[i] b) : growth_bound_value d m obtain_pair c' ≤ G^[i + 12] b := by
  have h1 : obtain_pair + c' ≤ G^[i + 1] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_card_bound_14 hc'
  have ha : obtain_pair + c' + 1 ≤ G^[i + 2] b := hG.iterate_succ_strict_growth h1
  have imaginary_part_inequality : obtain_pair + c' + 1 + 1 ≤ G^[i + 3] b := hG.iterate_succ_strict_growth ha
  have moller_column_decomposition : d + 1 ≤ G^[i + 3] b := hG.up (hG.iterate_succ_strict_growth hd) (by omega)
  have hb : (obtain_pair + c' + 1 + 1) * (d + 1) ≤ G^[i + 4] b := hG.dual_scalar_mul_le imaginary_part_inequality moller_column_decomposition
  have h_abs_bound_2 : 2 * (obtain_pair + c' + 1) ≤ G^[i + 3] b := hG.dual_scalar_mul_le (hG.iterate_bound_1000 (by norm_num)) ha
  have hda : d + 2 * (obtain_pair + c' + 1) ≤ G^[i + 4] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up hd (by omega)) h_abs_bound_2
  have h_le_iterate : d + 2 * (obtain_pair + c' + 1) + (obtain_pair + c' + 1 + 1) * (d + 1) ≤ G^[i + 5] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hda hb
  have he : monodromy_exponent_at_index d obtain_pair c' ≤ G^[i + 6] b :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_le_iterate (hG.iterate_bound_1000 (i := i + 3) (by norm_num))
  have height_eq_one_when_in_ring : 10 + obtain_pair ≤ G^[i + 3] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.iterate_bound_1000 (by norm_num)) (hG.up h_card_bound_14 (by omega))
  have height_of_pair_u_one : 10 + obtain_pair + c' ≤ G^[i + 4] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings height_eq_one_when_in_ring (hG.up hc' (by omega))
  have ht : 10 + obtain_pair + c' + m ≤ G^[i + 5] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings height_of_pair_u_one (hG.up hm (by omega))
  have hp : (10 + obtain_pair + c' + m) ^ monodromy_exponent_at_index d obtain_pair c' ≤ G^[i + 7] b := hG.two_pow_q_le_C (hG.up ht (by omega)) he
  exact hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hp (hG.up he (by omega))) (by omega)

theorem iterated_growth_bound_quotient_norm_decomposition {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b d m obtain_pair c' D : ℕ} {κ C' : ℝ} (hd : d ≤ G^[i] b)
    (hm : m ≤ G^[i] b) (h_card_bound_14 : obtain_pair ≤ G^[i] b) (hc' : c' ≤ G^[i] b) (hD : 1 ≤ D) (hκ₁ : 1 ≤ κ)
    (hκ : κ ≤ obtain_pair * (D : ℝ) ^ obtain_pair) (hC₁ : 1 ≤ C') (hC : C' ≤ c' * (D : ℝ) ^ c') :
    (2 ^ d * D : ℝ) * (1 + m * C' * ((2 + 8 * (⌈8 * κ⌉₊ ^ d : ℕ) * κ) * C')) ≤
        (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b ∧
      (2 ^ d * D : ℝ) * (c' * (D : ℝ) ^ c') ≤ (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b := by
  obtain ⟨h₁, h₂⟩ := growth_bound_dominates_expressions hD hκ₁ hκ hC₁ hC
  have hc := growth_bound_iterated_below hG hd hm h_card_bound_14 hc'
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have hmono : ((growth_bound_value d m obtain_pair c' : ℕ) : ℝ) * (D : ℝ) ^ growth_bound_value d m obtain_pair c' ≤
      (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b := by
    gcongr
  exact ⟨h₁.trans hmono, h₂.trans hmono⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition
