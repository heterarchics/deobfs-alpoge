module
public import Proofs.geom_sum_factorization_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

namespace separation_bound_geom_sum

def partial_sum_in_set {ι : Type*} (k : ℕ) (a : ℝ) (hat_predicate def_growth_condition : Finset ι) (c : ι → ℝ) (p d : ι → ℕ) (s t : ℝ) : ℝ :=
  a * s ^ 2 * t ^ k + ∑ i ∈ hat_predicate, c i * t ^ d i + ∑ i ∈ def_growth_condition, c i * s ^ p i * t ^ d i

theorem power_bound_inequality_separation_bound_geom_sum {σ Y : ℝ} (hσ : 0 < σ) (hY : 1 ≤ Y) (sigma_y_prime_eq : σ ≤ Y) {k p j : ℕ} (hp : 1 ≤ p)
    (hpj : p + j ≤ k + 1) (kernel_nonzero : ¬ (p = 1 ∧ j = k)) :
    Y * ((2 * σ) ^ p * Y ^ j) ≤ 2 ^ p * (σ * (1 + σ)) * Y ^ k := by
  have reindexed_eq : 0 ≤ Y ^ k := by positivity
  rcases Nat.lt_or_ge p 2 with h | h
  · obtain rfl : p = 1 := by omega
    have hj : j + 1 ≤ k := by omega
    have h1 : Y ^ (j + 1) ≤ Y ^ k := pow_le_pow_right₀ hY hj
    calc Y * ((2 * σ) ^ 1 * Y ^ j) = 2 * σ * Y ^ (j + 1) := by ring
      _ ≤ 2 * σ * Y ^ k := by gcongr
      _ ≤ 2 ^ 1 * (σ * (1 + σ)) * Y ^ k := by
        have h3 : 0 ≤ σ ^ 2 * Y ^ k := by positivity
        nlinarith [h3]
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have hj : q + j + 1 ≤ k := by omega
    have h1 : σ ^ q ≤ Y ^ q := pow_le_pow_left₀ hσ.le sigma_y_prime_eq q
    have h2 : Y ^ (q + j + 1) ≤ Y ^ k := pow_le_pow_right₀ hY hj
    calc Y * ((2 * σ) ^ (q + 2) * Y ^ j) = 2 ^ (q + 2) * σ ^ 2 * (σ ^ q * Y ^ (j + 1)) := by ring
      _ ≤ 2 ^ (q + 2) * σ ^ 2 * (Y ^ q * Y ^ (j + 1)) := by gcongr
      _ = 2 ^ (q + 2) * σ ^ 2 * Y ^ (q + j + 1) := by ring
      _ ≤ 2 ^ (q + 2) * σ ^ 2 * Y ^ k := by gcongr
      _ ≤ 2 ^ (q + 2) * (σ * (1 + σ)) * Y ^ k := by gcongr; nlinarith

theorem separation_bound_main {ι : Type*} (k : ℕ) (a : ℝ) (ha : a ≠ 0) (hat_predicate def_growth_condition : Finset ι) (c : ι → ℝ) (p d : ι → ℕ)
    (hSA : ∀ i ∈ hat_predicate, c i ≠ 0) (hinj : Set.InjOn d hat_predicate)
    (hSR : ∀ i ∈ def_growth_condition, 1 ≤ p i ∧ p i + d i ≤ k + 1 ∧ ¬ (p i = 1 ∧ d i = k)) {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B σ G : ℝ) (s t : Fin 2 → ℝ), C ≤ B → C ≤ σ * B → σ ≤ B →
      G ≤ σ ^ 2 * B ^ k → 0 < s 0 * s 1 → 0 < t 0 * t 1 → (∀ i, σ ≤ |s i| ∧ |s i| ≤ 2 * σ ∧
        e * B ≤ |t i| ∧ e * |t i| ≤ B ∧ |partial_sum_in_set k a hat_predicate def_growth_condition c p d (s i) (t i)| ≤ G) →
      |s 0 - s 1| ≤ C * (G / (σ * B ^ k) + |t 0 - t 1| * σ / B) := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = e ^ 2 := ⟨_, rfl⟩
  have h_delta_bound_3 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨unit_approximation_set, bounded_growth_subalgebra, hA⟩ := linear_combination_geom_sum_bound hat_predicate c d h_delta_bound_3 hSA hinj
  obtain ⟨dimension_equals_height, k_div_r_nonneg⟩ : ∃ x : ℝ, x = ∑ i ∈ def_growth_condition, |c i| * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨h_growth_sum_2, hKP⟩ : ∃ x : ℝ, x = ∑ i ∈ def_growth_condition, |c i| * p i * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨h_growth_sum, h_finrank_le⟩ : ∃ x : ℝ, x = ∑ i ∈ def_growth_condition, |c i| * d i * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨quotient_rep, h_spectral_bound⟩ : ∃ x : ℝ, x = 4 * k * |a| + max unit_approximation_set 0 * (1 + 4 * |a| + dimension_equals_height) + h_growth_sum := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ x : ℝ, x = |a| * ρ ^ k := ⟨_, rfl⟩
  have ha0 : 0 < |a| := abs_pos.mpr ha
  have l_pos : 0 < L := by rw [hL]; positivity
  have dimension_upper_bound : 0 ≤ dimension_equals_height := by rw [k_div_r_nonneg]; exact Finset.sum_nonneg fun i _ => by positivity
  have sum_nonneg_5 : 0 ≤ h_growth_sum_2 := by rw [hKP]; exact Finset.sum_nonneg fun i _ => by positivity
  have h_sum_nonneg : 0 ≤ h_growth_sum := by rw [h_finrank_le]; exact Finset.sum_nonneg fun i _ => by positivity
  have max_nonneg : 0 ≤ max unit_approximation_set 0 := le_max_right _ _
  have h_upper_bound_7 : 0 ≤ quotient_rep := by rw [h_spectral_bound]; positivity
  have zero_character_bounded_denominator : 0 ≤ (h_growth_sum_2 + 2 + quotient_rep) / L := by positivity
  refine ⟨2 + |bounded_growth_subalgebra| + (h_growth_sum_2 + 2 + quotient_rep) / L, by linarith [abs_nonneg bounded_growth_subalgebra], ?_⟩
  intro B σ G s t hB sigma_b_ne_zero hσ hG hs _ht h_cone_admissibility
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x = 2 + |bounded_growth_subalgebra| + (h_growth_sum_2 + 2 + quotient_rep) / L := ⟨_, rfl⟩
  rw [← hC] at hB sigma_b_ne_zero ⊢
  have orbit_separation : h_growth_sum_2 + 2 + quotient_rep ≤ C * L := by
    have h1 : (h_growth_sum_2 + 2 + quotient_rep) / L * L = h_growth_sum_2 + 2 + quotient_rep := div_mul_cancel₀ _ l_pos.ne'
    have h2 : 0 ≤ (2 + |bounded_growth_subalgebra|) * L := by positivity
    rw [hC, add_mul, h1]; linarith
  have implication_chain : 2 ≤ C := by rw [hC]; linarith [abs_nonneg bounded_growth_subalgebra]
  have twisted_period_cond : bounded_growth_subalgebra ≤ C := by rw [hC]; linarith [le_abs_self bounded_growth_subalgebra]
  obtain ⟨h_pair_bound, h_cons_le_sum, h_last_6, h_sum_pairs, cons_le_sum_pairs⟩ := h_cone_admissibility 0
  obtain ⟨h_property_5, h_bound_53, t1_lt_w_l, valuation_bound_3, hv1⟩ := h_cone_admissibility 1
  have hB0 : 0 < B := by linarith
  have h_sigma_exists : 0 < σ := by
    by_contra hn
    rw [not_lt] at hn
    linarith [mul_le_mul_of_nonneg_right hn hB0.le]
  have he1 : e ≤ 1 := by
    have h1 : e * (e * B) ≤ B := le_trans (mul_le_mul_of_nonneg_left h_last_6 he.le) h_sum_pairs
    by_contra hn
    rw [not_le] at hn
    have h3 : 1 < e * e := one_lt_mul_of_lt_of_le hn hn.le
    have h4 : B < (e * e) * B := lt_mul_of_one_lt_left hB0 h3
    rw [mul_assoc] at h4
    linarith
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = B / e := ⟨_, rfl⟩
  have h_sl3_instance : B ≤ Y := by rw [hY, le_div_iff₀ he]; exact mul_le_of_le_one_right hB0.le he1
  have log_height_nonneg_2 : 0 < Y := by linarith
  have h_r_bound_le_qy : 1 ≤ Y := by linarith
  have sigma_y_prime_eq : σ ≤ Y := by linarith
  have htY : ∀ i, |t i| ≤ Y := fun i => by
    rw [hY, le_div_iff₀ he]; linarith [(h_cone_admissibility i).2.2.2.1]
  have y_le_threshold_sq : ∀ i, ρ * Y ≤ |t i| := fun i => by
    have h1 : ρ * Y = e * B := by rw [hρ, hY]; field_simp
    rw [h1]; exact (h_cone_admissibility i).2.2.1
  have c_le_sigma_y : C ≤ σ * Y := le_trans sigma_b_ne_zero (mul_le_mul_of_nonneg_left h_sl3_instance h_sigma_exists.le)
  have h_second_3 : C ≤ Y := le_trans hB h_sl3_instance
  have h_one_plus_sigma_le : 1 + σ ≤ σ * Y := by
    have h2 : σ * 2 ≤ σ * Y := mul_le_mul_of_nonneg_left (by linarith) h_sigma_exists.le
    linarith
  have h_sigma_inequality : (1 + σ) * C ≤ 2 * (σ * Y) := by
    have h2 : σ * C ≤ σ * Y := mul_le_mul_of_nonneg_left h_second_3 h_sigma_exists.le
    have h3 : (1 + σ) * C = C + σ * C := by ring
    linarith
  have h_min_spec : 0 ≤ G := le_trans (abs_nonneg _) cons_le_sum_pairs
  have h_nat_degree_lt : G ≤ σ ^ 2 * Y ^ k :=
    le_trans hG (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0.le h_sl3_instance k) (by positivity))
  have hw1 : ∀ i ∈ def_growth_condition, Y * ((2 * σ) ^ p i * Y ^ d i) ≤ 2 ^ p i * (σ * (1 + σ)) * Y ^ k :=
    fun i hi => power_bound_inequality_separation_bound_geom_sum h_sigma_exists h_r_bound_le_qy sigma_y_prime_eq (hSR i hi).1 (hSR i hi).2.1 (hSR i hi).2.2
  have exists_lift_with_decomposition : ∀ i ∈ def_growth_condition, (2 * σ) ^ p i * Y ^ d i ≤ 2 ^ p i * σ ^ 2 * Y ^ k := fun i hi => by
    have h3 : 2 ^ p i * (σ * (1 + σ)) * Y ^ k ≤ Y * (2 ^ p i * σ ^ 2 * Y ^ k) := by
      have h4 : 0 ≤ (2 : ℝ) ^ p i * σ * Y ^ k := by positivity
      calc 2 ^ p i * (σ * (1 + σ)) * Y ^ k = (2 ^ p i * σ * Y ^ k) * (1 + σ) := by ring
        _ ≤ (2 ^ p i * σ * Y ^ k) * (σ * Y) := mul_le_mul_of_nonneg_left h_one_plus_sigma_le h4
        _ = Y * (2 ^ p i * σ ^ 2 * Y ^ k) := by ring
    exact le_of_mul_le_mul_left (le_trans (hw1 i hi) h3) log_height_nonneg_2
  have homogeneous_submodule_as_span : ∀ i, ∀ n : ℕ, |s i| ^ n ≤ (2 * σ) ^ n := fun i n =>
    pow_le_pow_left₀ (abs_nonneg _) (h_cone_admissibility i).2.1 n
  have htp : ∀ i, ∀ n : ℕ, |t i| ^ n ≤ Y ^ n := fun i n => pow_le_pow_left₀ (abs_nonneg _) (htY i) n
  obtain ⟨gamma_matrix_symplectic_identities, hPR⟩ : ∃ x : ℝ, x = ∑ i ∈ def_growth_condition, c i * geom_sum_2 (s 0) (s 1) (p i) * t 0 ^ d i := ⟨_, rfl⟩
  obtain ⟨integral_fixed_point_structure, bounded_section_degree⟩ : ∃ x : ℝ, x = ∑ i ∈ hat_predicate, c i * geom_sum_2 (t 0) (t 1) (d i) := ⟨_, rfl⟩
  obtain ⟨has_sesquilinear_decomposition, hQR⟩ : ∃ x : ℝ, x = ∑ i ∈ def_growth_condition, c i * s 1 ^ p i * geom_sum_2 (t 0) (t 1) (d i) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = a * (s 0 + s 1) * t 0 ^ k + gamma_matrix_symplectic_identities := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = a * s 1 ^ 2 * geom_sum_2 (t 0) (t 1) k + integral_fixed_point_structure + has_sesquilinear_decomposition := ⟨_, rfl⟩
  have fiber_product_construction : partial_sum_in_set k a hat_predicate def_growth_condition c p d (s 0) (t 0) - partial_sum_in_set k a hat_predicate def_growth_condition c p d (s 1) (t 1) =
      (s 0 - s 1) * P + (t 0 - t 1) * Q := by
    have eA : ∑ i ∈ hat_predicate, c i * t 0 ^ d i - ∑ i ∈ hat_predicate, c i * t 1 ^ d i = (t 0 - t 1) * integral_fixed_point_structure := by
      rw [← Finset.sum_sub_distrib, bounded_section_degree, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (c i) * pow_sub_pow_factorization (t 0) (t 1) (d i)
    have inverse_complexity_factor : ∑ i ∈ def_growth_condition, c i * s 0 ^ p i * t 0 ^ d i - ∑ i ∈ def_growth_condition, c i * s 1 ^ p i * t 1 ^ d i =
        (s 0 - s 1) * gamma_matrix_symplectic_identities + (t 0 - t 1) * has_sesquilinear_decomposition := by
      rw [← Finset.sum_sub_distrib, hPR, hQR, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (c i * t 0 ^ d i) * pow_sub_pow_factorization (s 0) (s 1) (p i) +
        (c i * s 1 ^ p i) * pow_sub_pow_factorization (t 0) (t 1) (d i)
    have derivation_mul_valuation_bound_valuation_quadratic_form_bounds := pow_sub_pow_factorization (t 0) (t 1) k
    simp only [partial_sum_in_set]
    rw [hP, hQ]
    linear_combination eA + inverse_complexity_factor + (a * s 1 ^ 2) * derivation_mul_valuation_bound_valuation_quadratic_form_bounds
  have sigma_y_bound : 2 * σ * Y * |gamma_matrix_symplectic_identities| ≤ h_growth_sum_2 * (σ * (1 + σ)) * Y ^ k := by
    have h1 : 2 * σ * Y * |gamma_matrix_symplectic_identities| ≤
        ∑ i ∈ def_growth_condition, 2 * σ * Y * (|c i| * |geom_sum_2 (s 0) (s 1) (p i)| * |t 0| ^ d i) := by
      rw [← Finset.mul_sum, hPR]
      refine mul_le_mul_of_nonneg_left
        (le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)) (by positivity)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_mul, abs_pow]
    refine le_trans h1 ?_
    rw [hKP, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hq := geom_sum_bound (h_cone_admissibility 0).2.1 (h_cone_admissibility 1).2.1 (p i)
    calc 2 * σ * Y * (|c i| * |geom_sum_2 (s 0) (s 1) (p i)| * |t 0| ^ d i)
        = |c i| * ((2 * σ) * |geom_sum_2 (s 0) (s 1) (p i)|) * (Y * |t 0| ^ d i) := by ring
      _ ≤ |c i| * (p i * (2 * σ) ^ p i) * (Y * Y ^ d i) := by
          gcongr
          exact htY 0
      _ = |c i| * p i * (Y * ((2 * σ) ^ p i * Y ^ d i)) := by ring
      _ ≤ |c i| * p i * (2 ^ p i * (σ * (1 + σ)) * Y ^ k) :=
          mul_le_mul_of_nonneg_left (hw1 i hi) (by positivity)
      _ = |c i| * p i * 2 ^ p i * (σ * (1 + σ)) * Y ^ k := by ring
  have symplectic_identities : |gamma_matrix_symplectic_identities| ≤ L * σ * Y ^ k := by
    have hpos : 0 < 2 * σ * Y := by positivity
    have reindexed_eq : 0 ≤ Y ^ k := by positivity
    have h1 : 2 * σ * Y * (C * |gamma_matrix_symplectic_identities|) ≤ 2 * σ * Y * (h_growth_sum_2 * σ * Y ^ k) := by
      calc 2 * σ * Y * (C * |gamma_matrix_symplectic_identities|) = C * (2 * σ * Y * |gamma_matrix_symplectic_identities|) := by ring
        _ ≤ C * (h_growth_sum_2 * (σ * (1 + σ)) * Y ^ k) := by gcongr
        _ = (h_growth_sum_2 * σ * Y ^ k) * ((1 + σ) * C) := by ring
        _ ≤ (h_growth_sum_2 * σ * Y ^ k) * (2 * (σ * Y)) := by gcongr
        _ = 2 * σ * Y * (h_growth_sum_2 * σ * Y ^ k) := by ring
    have h2 : C * |gamma_matrix_symplectic_identities| ≤ h_growth_sum_2 * σ * Y ^ k := le_of_mul_le_mul_left h1 hpos
    have h3 : h_growth_sum_2 * σ * Y ^ k ≤ (C * L) * σ * Y ^ k := by gcongr; linarith
    have h4 : C * |gamma_matrix_symplectic_identities| ≤ C * (L * σ * Y ^ k) := by linarith
    exact le_of_mul_le_mul_left h4 (by linarith)
  have hsub : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y => by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  have hsum : |s 0 + s 1| = |s 0| + |s 1| := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos (by linarith)]
    · rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg (by linarith)]; ring
  have log_bound : 2 * (L * σ * Y ^ k) ≤ |a * (s 0 + s 1) * t 0 ^ k| := by
    rw [abs_mul, abs_mul, abs_pow, hsum, hL]
    have h1 : (ρ * Y) ^ k ≤ |t 0| ^ k := pow_le_pow_left₀ (by positivity) (y_le_threshold_sq 0) k
    have h2 : 2 * σ ≤ |s 0| + |s 1| := by linarith
    calc 2 * (|a| * ρ ^ k * σ * Y ^ k) = |a| * (2 * σ) * (ρ * Y) ^ k := by ring
      _ ≤ |a| * (|s 0| + |s 1|) * |t 0| ^ k := by gcongr
  have hPb : L * σ * Y ^ k ≤ |P| := by
    have h1 := abs_add_le P (-gamma_matrix_symplectic_identities)
    rw [abs_neg, show P + -gamma_matrix_symplectic_identities = a * (s 0 + s 1) * t 0 ^ k by rw [hP]; ring] at h1
    linarith
  have hA1 : |∑ i ∈ hat_predicate, c i * t 1 ^ d i| ≤ (1 + 4 * |a| + dimension_equals_height) * (σ ^ 2 * Y ^ k) := by
    have hR1 : |∑ i ∈ def_growth_condition, c i * s 1 ^ p i * t 1 ^ d i| ≤ dimension_equals_height * (σ ^ 2 * Y ^ k) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [k_div_r_nonneg, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |c i| * |s 1| ^ p i * |t 1| ^ d i ≤ |c i| * ((2 * σ) ^ p i * Y ^ d i) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (homogeneous_submodule_as_span 1 (p i)) (htp 1 (d i)) (by positivity)
              (by positivity)) (abs_nonneg _)
        _ ≤ |c i| * (2 ^ p i * σ ^ 2 * Y ^ k) := mul_le_mul_of_nonneg_left (exists_lift_with_decomposition i hi) (abs_nonneg _)
        _ = |c i| * 2 ^ p i * (σ ^ 2 * Y ^ k) := by ring
    have hM1 : |a * s 1 ^ 2 * t 1 ^ k| ≤ 4 * |a| * (σ ^ 2 * Y ^ k) := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |a| * |s 1| ^ 2 * |t 1| ^ k ≤ |a| * (2 * σ) ^ 2 * Y ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_left (homogeneous_submodule_as_span 1 2) (abs_nonneg _)) (htp 1 k)
              (by positivity) (by positivity)
        _ = 4 * |a| * (σ ^ 2 * Y ^ k) := by ring
    have e1 : ∑ i ∈ hat_predicate, c i * t 1 ^ d i =
        partial_sum_in_set k a hat_predicate def_growth_condition c p d (s 1) (t 1) - a * s 1 ^ 2 * t 1 ^ k -
        ∑ i ∈ def_growth_condition, c i * s 1 ^ p i * t 1 ^ d i := by
      simp only [partial_sum_in_set]; ring
    rw [e1]
    have h4 := hsub (partial_sum_in_set k a hat_predicate def_growth_condition c p d (s 1) (t 1) - a * s 1 ^ 2 * t 1 ^ k)
      (∑ i ∈ def_growth_condition, c i * s 1 ^ p i * t 1 ^ d i)
    have h5 := hsub (partial_sum_in_set k a hat_predicate def_growth_condition c p d (s 1) (t 1)) (a * s 1 ^ 2 * t 1 ^ k)
    linarith
  have hQb : Y * |Q| ≤ quotient_rep * (σ ^ 2 * Y ^ k) := by
    have integral_valued_implies_bounded_denominator : Y * |a * s 1 ^ 2 * geom_sum_2 (t 0) (t 1) k| ≤ 4 * k * |a| * (σ ^ 2 * Y ^ k) := by
      rw [abs_mul, abs_mul, abs_pow]
      have hq := geom_sum_bound (htY 0) (htY 1) k
      calc Y * (|a| * |s 1| ^ 2 * |geom_sum_2 (t 0) (t 1) k|)
          = |a| * |s 1| ^ 2 * (Y * |geom_sum_2 (t 0) (t 1) k|) := by ring
        _ ≤ |a| * (2 * σ) ^ 2 * (k * Y ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (homogeneous_submodule_as_span 1 2) (abs_nonneg _)) hq (by positivity)
              (by positivity)
        _ = 4 * k * |a| * (σ ^ 2 * Y ^ k) := by ring
    have norm_inv_two_rat_le_one : Y * |integral_fixed_point_structure| ≤ max unit_approximation_set 0 * ((1 + 4 * |a| + dimension_equals_height) * (σ ^ 2 * Y ^ k)) := by
      have h1 := hA Y (t 0) (t 1) (by linarith) (htY 0) (htY 1) (y_le_threshold_sq 1)
      rw [← bounded_section_degree] at h1
      calc Y * |integral_fixed_point_structure| ≤ unit_approximation_set * |∑ i ∈ hat_predicate, c i * t 1 ^ d i| := h1
        _ ≤ max unit_approximation_set 0 * |∑ i ∈ hat_predicate, c i * t 1 ^ d i| :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ ≤ max unit_approximation_set 0 * ((1 + 4 * |a| + dimension_equals_height) * (σ ^ 2 * Y ^ k)) := mul_le_mul_of_nonneg_left hA1 max_nonneg
    have hq3 : Y * |has_sesquilinear_decomposition| ≤ h_growth_sum * (σ ^ 2 * Y ^ k) := by
      rw [hQR, h_finrank_le, Finset.sum_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) log_height_nonneg_2.le) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, abs_pow]
      have hq := geom_sum_bound (htY 0) (htY 1) (d i)
      calc Y * (|c i| * |s 1| ^ p i * |geom_sum_2 (t 0) (t 1) (d i)|)
          = |c i| * |s 1| ^ p i * (Y * |geom_sum_2 (t 0) (t 1) (d i)|) := by ring
        _ ≤ |c i| * (2 * σ) ^ p i * (d i * Y ^ d i) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (homogeneous_submodule_as_span 1 (p i)) (abs_nonneg _)) hq (by positivity)
              (by positivity)
        _ = |c i| * d i * ((2 * σ) ^ p i * Y ^ d i) := by ring
        _ ≤ |c i| * d i * (2 ^ p i * σ ^ 2 * Y ^ k) :=
            mul_le_mul_of_nonneg_left (exists_lift_with_decomposition i hi) (by positivity)
        _ = |c i| * d i * 2 ^ p i * (σ ^ 2 * Y ^ k) := by ring
    have h4 : |Q| ≤ |a * s 1 ^ 2 * geom_sum_2 (t 0) (t 1) k| + |integral_fixed_point_structure| + |has_sesquilinear_decomposition| := by
      rw [hQ]
      linarith [abs_add_le (a * s 1 ^ 2 * geom_sum_2 (t 0) (t 1) k) integral_fixed_point_structure,
        abs_add_le (a * s 1 ^ 2 * geom_sum_2 (t 0) (t 1) k + integral_fixed_point_structure) has_sesquilinear_decomposition]
    have h5 := mul_le_mul_of_nonneg_left h4 log_height_nonneg_2.le
    rw [h_spectral_bound]
    linarith
  have nonlattice_tuple_shift : |s 0 - s 1| * |P| ≤ 2 * G + |t 0 - t 1| * |Q| := by
    have h1 : (s 0 - s 1) * P =
        (partial_sum_in_set k a hat_predicate def_growth_condition c p d (s 0) (t 0) - partial_sum_in_set k a hat_predicate def_growth_condition c p d (s 1) (t 1)) -
        (t 0 - t 1) * Q := by rw [fiber_product_construction]; ring
    rw [← abs_mul, h1]
    have h2 := hsub (partial_sum_in_set k a hat_predicate def_growth_condition c p d (s 0) (t 0) - partial_sum_in_set k a hat_predicate def_growth_condition c p d (s 1) (t 1))
      ((t 0 - t 1) * Q)
    have h3 := hsub (partial_sum_in_set k a hat_predicate def_growth_condition c p d (s 0) (t 0)) (partial_sum_in_set k a hat_predicate def_growth_condition c p d (s 1) (t 1))
    rw [abs_mul] at h2
    linarith
  have h_minkowski_growth : |s 0 - s 1| * (L * σ * Y ^ (k + 1)) ≤
      2 * G * Y + quotient_rep * |t 0 - t 1| * (σ ^ 2 * Y ^ k) := by
    have h1 : |s 0 - s 1| * (L * σ * Y ^ k) ≤ |s 0 - s 1| * |P| :=
      mul_le_mul_of_nonneg_left hPb (abs_nonneg _)
    have h2 : |t 0 - t 1| * (Y * |Q|) ≤ |t 0 - t 1| * (quotient_rep * (σ ^ 2 * Y ^ k)) :=
      mul_le_mul_of_nonneg_left hQb (abs_nonneg _)
    have h3 : |s 0 - s 1| * (L * σ * Y ^ (k + 1)) = Y * (|s 0 - s 1| * (L * σ * Y ^ k)) := by ring
    have h4 := mul_le_mul_of_nonneg_left (le_trans h1 nonlattice_tuple_shift) log_height_nonneg_2.le
    rw [h3]
    linarith
  have hW : |s 0 - s 1| ≤ C * (G / (σ * Y ^ k) + |t 0 - t 1| * σ / Y) := by
    have hpos : 0 < L * σ * Y ^ (k + 1) := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    have e1 : C * (G / (σ * Y ^ k) + |t 0 - t 1| * σ / Y) * (L * σ * Y ^ (k + 1)) =
        (C * L) * (G * Y + |t 0 - t 1| * (σ ^ 2 * Y ^ k)) := by
      have nonunit_preservation := h_sigma_exists.ne'
      have h_strict_witness := log_height_nonneg_2.ne'
      field_simp
      ring
    rw [e1]
    have h1 : 0 ≤ G * Y := by positivity
    have h2 : 0 ≤ |t 0 - t 1| * (σ ^ 2 * Y ^ k) := by positivity
    have h3 : 2 * (G * Y) ≤ (C * L) * (G * Y) := mul_le_mul_of_nonneg_right (by linarith) h1
    have h4 : quotient_rep * (|t 0 - t 1| * (σ ^ 2 * Y ^ k)) ≤ (C * L) * (|t 0 - t 1| * (σ ^ 2 * Y ^ k)) :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    linarith
  refine le_trans hW (mul_le_mul_of_nonneg_left ?_ (by linarith))
  gcongr

end separation_bound_geom_sum

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
