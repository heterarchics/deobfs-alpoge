import Proofs.adelic_height_approximation
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Height

open Module

namespace frame_height_telescoping

theorem telescoping_bound_by_partial_sum (d a : ℕ → ℝ) {k J : ℕ} (h_inv_k_le_h_j : k ≤ J) (h1 : ∀ j < k, d j - d (j + 1) ≤ a j)
    (h2 : ∀ j, d j - d (j + 1) ≤ 0) : d 0 - d J ≤ ∑ j ∈ Finset.range k, a j := by
  have e := Finset.sum_range_sub' d J
  rw [← Finset.sum_range_add_sum_Ico _ h_inv_k_le_h_j] at e
  have hA : ∑ j ∈ Finset.range k, (d j - d (j + 1)) ≤ ∑ j ∈ Finset.range k, a j :=
    Finset.sum_le_sum fun j hj => h1 j (Finset.mem_range.1 hj)
  have hB : ∑ j ∈ Finset.Ico k J, (d j - d (j + 1)) ≤ 0 := Finset.sum_nonpos fun j _ => h2 j
  linarith

theorem arithmetic_series_formula (n : ℝ) (k : ℕ) : ∑ j ∈ Finset.range k, (n + j) = k * n + k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem cardinality_rank_sum_bound {la scaled_la_minus_delta h g : ℝ}
    (H : ∀ m : ℕ, 1 ≤ m → la + ((m : ℝ) + 1) * m / 2 * scaled_la_minus_delta ≤ h * (g * m * ((2 * g - 2) * m - 1))) :
    scaled_la_minus_delta ≤ 4 * g * (g - 1) * h := by
  by_contra hlt
  rw [not_le] at hlt
  have hδ : 0 < scaled_la_minus_delta / 2 - 2 * g * (g - 1) * h := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((|scaled_la_minus_delta / 2 + h * g| + |la|) / (scaled_la_minus_delta / 2 - 2 * g * (g - 1) * h) + 1)
  have hq : 0 ≤ (|scaled_la_minus_delta / 2 + h * g| + |la|) / (scaled_la_minus_delta / 2 - 2 * g * (g - 1) * h) := by positivity
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have h_m_le_delta : |scaled_la_minus_delta / 2 + h * g| + |la| < m * (scaled_la_minus_delta / 2 - 2 * g * (g - 1) * h) := by
    have := (div_lt_iff₀ hδ).1 (by linarith : (|scaled_la_minus_delta / 2 + h * g| + |la|) / (scaled_la_minus_delta / 2 - 2 * g * (g - 1) * h) < m)
    linarith
  have key := H m (by exact_mod_cast hm1)
  have h1 : -(m * (scaled_la_minus_delta / 2 + h * g)) ≤ m * |scaled_la_minus_delta / 2 + h * g| := by
    nlinarith [neg_le_abs (scaled_la_minus_delta / 2 + h * g)]
  have h2 : |la| ≤ m * |la| := by nlinarith [abs_nonneg la]
  have h3 : m * (|scaled_la_minus_delta / 2 + h * g| + |la|) < m * (m * (scaled_la_minus_delta / 2 - 2 * g * (g - 1) * h)) :=
    mul_lt_mul_of_pos_left h_m_le_delta (by linarith)
  nlinarith [neg_le_abs la]

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω}

theorem frame_height_of_smul_plus_single (X : Frame Ω F) (hK : frame_canonical_rank_formula) (n j : ℤ) (x : valuation_subring_data_reduced_basis_valuation Ω F) :
    (n • X.K + -Finsupp.single x j).degree_2 = n * (2 * genus_2 Ω F - 2) - j := by
  rw [divisor_data.add_is_additive, divisor_data.valuation_neg_reduced_basis_valuation, divisor_data.divisor_smul_coeff, hK Ω F X]
  simp [divisor_data.degree_2, Finsupp.sum_single_index]
  ring

theorem frame_rank_distinctness (orbit_separation : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (x : valuation_subring_data_reduced_basis_valuation Ω F) (n : ℤ) (j : ℕ)
    (hj : 2 * (genus_2 Ω F : ℤ) ≤ n * (2 * genus_2 Ω F - 2) - j) :
    X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ X.R n (-Finsupp.single x (j : ℤ)) := by
  intro heq
  have h := orbit_separation.rank_decrease Ω F (n • X.K + -Finsupp.single x (j : ℤ)) x
    (by rw [frame_height_of_smul_plus_single X orbit_separation.rank_formula_3]; exact hj)
  have e : n • X.K + -Finsupp.single x (j : ℤ) - Finsupp.single x 1 =
      n • X.K + -Finsupp.single x ((j : ℤ) + 1) := by
    rw [Finsupp.single_add]; abel
  rw [e] at h
  change bounded_element_submodule Ω _ = bounded_element_submodule Ω _ at heq
  rw [heq] at h
  omega

theorem frame_vanishing_beyond_threshold (orbit_separation : conjecture_bundle_reduced_basis_valuation) (h_height_chain : height_function_properties_height_implication_chain) (hB : transcendental_extension_setup L t) (C : derivation_interpolation_data L F t) {n : ℤ}
    (normalized_cross_term : admissible_norm (C.ν n) (C.X.R n 0)) (x : valuation_subring_data_reduced_basis_valuation Ω F) (J : ℕ)
    (left_kernel_of_one_minus_eps : n * (2 * genus_2 Ω F - 2) < J) : sup_value C n (Finsupp.single x (J : ℤ)) = 0 := by
  have h0 : C.X.R n (-Finsupp.single x (J : ℤ)) = ⊥ := by
    show bounded_element_submodule Ω (n • C.X.K + -Finsupp.single x (J : ℤ)) = ⊥
    exact orbit_separation.neg_degree_trivial Ω F _ (by rw [frame_height_of_smul_plus_single C.X orbit_separation.rank_formula_3]; linarith)
  unfold sup_value
  rw [h0]
  exact (h_height_chain L Ω t hB F (C.ν n) (C.X.R n 0) 0 normalized_cross_term).1

end frame_height_telescoping

open frame_height_telescoping in
theorem main_result_height : height_implication_chain_9 := by
  intro orbit_separation make_bound_element bound_element_intro h_height_chain hSU L Ω F _ _ _ _ _ _ t hB hg C x h hx hh
  apply cardinality_rank_sum_bound (la := C.la)
  intro m hm
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = m + 1 := ⟨_, rfl⟩
  have hn2 : (2 : ℤ) ≤ n := by omega
  have normalized_cross_term := (make_bound_element L Ω F t hB hg C n hn2).1
  have bound_n := (bound_element_intro L Ω F t hB hg C).2.2 n hn2
  have hg1 : (2 : ℤ) ≤ genus_2 Ω F := by exact_mod_cast hg
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = 2 * ((genus_2 Ω F : ℤ) - 1) * m - 1 :=
    ⟨_, Int.toNat_of_nonneg (by nlinarith)⟩
  have reduce_polynomial_identity_to_S : ∀ j : ℕ, C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ C.X.R n (-Finsupp.single x (j : ℤ)) →
      sup_value C n (Finsupp.single x (j : ℤ)) - sup_value C n (Finsupp.single x ((j : ℤ) + 1)) ≤ ((n : ℝ) + j) * h :=
    fun j hj => hSU L Ω F t hB hg C x h hx n hn2 j hj
  have max_reverse_upper := telescoping_bound_by_partial_sum (fun j : ℕ => sup_value C n (Finsupp.single x (j : ℤ))) (fun j => ((n : ℝ) + j) * h)
    (k := k) (J := k + 2 * genus_2 Ω F) (by omega)
    (fun j hj => by
      have hj' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hj
      simpa using reduce_polynomial_identity_to_S j (frame_rank_distinctness orbit_separation C.X x n j (by rw [hn]; nlinarith)))
    (fun j => by
      by_cases he : C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) = C.X.R n (-Finsupp.single x (j : ℤ))
      · simp only [sup_value, Nat.cast_add, Nat.cast_one, he, sub_self, le_refl]
      · have hnj : (0 : ℝ) ≤ (n : ℝ) + j := by
          have : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
          positivity
        simpa using (reduce_polynomial_identity_to_S j he).trans (mul_nonpos_of_nonneg_of_nonpos hnj hh))
  have h_integrable_9 := frame_vanishing_beyond_threshold orbit_separation h_height_chain hB C normalized_cross_term x (k + 2 * genus_2 Ω F) (by push_cast; rw [hn]; nlinarith)
  simp only [Nat.cast_zero, Finsupp.single_zero] at max_reverse_upper
  rw [h_integrable_9, ← Finset.sum_mul, arithmetic_series_formula] at max_reverse_upper
  have house_zero_eq_zero_house_function_and_theta_polynomials : sup_value C n 0 = volume_of_submodule (C.ν n) (C.X.R n 0) := by simp [sup_value]
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, bound_n] at max_reverse_upper
  have hnR : (n : ℝ) = m + 1 := by rw [hn]; push_cast; ring
  have h_k_le_d : (k : ℝ) = 2 * ((genus_2 Ω F : ℝ) - 1) * m - 1 := by exact_mod_cast hk
  rw [hnR, h_k_le_d] at max_reverse_upper
  nlinarith [max_reverse_upper]

end bounded_height_framework.reduced_basis_valuation.Height
