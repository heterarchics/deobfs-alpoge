import Proofs.multiplicity_chart_invariance
import Proofs.homogeneous_approx_bound
import Proofs.factorial_binomial_bound
import Proofs.pi_single_norm_bounds

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds

open Filter Topology
open homogeneous_approximation factorial_binomial_inequality pi_single_norm_and_approximation_bounds

private theorem continuous_linear_map_single (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (i : Fin 3) (t : ℝ) :
    D (Pi.single i t) = t * D (Pi.single i 1) := by
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private theorem approximation_error_bound_valuation_dimension_and_covering_bounds {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q e y : Fin 3 → ℝ}
    {D : (Fin 3 → ℝ) →L[ℝ] ℝ} {δ r l Q : ℝ}
    (hE : ∀ l' > (0 : ℝ), ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l' →
      |v (l' • x + z) - l' ^ (n + 1) * v x - l' ^ n * D z| ≤ δ * l' ^ n * ‖z‖)
    (hδ : 0 < δ) (hl : 0 < l) (he : ‖e‖ ≤ 1) (hQ : ‖k‖ + ‖q‖ ≤ Q) (lead_neq_r : 1 + c + Q ≤ r * l)
    (h_y_decomp : y = l • x + e) {m : ℕ} (hm : 1 ≤ m) :
    v (k + (m : ℝ) • (y + Pi.single 0 (c : ℝ)) - q) ≤
      (m : ℝ) ^ n * m * (l * l ^ n * v x) + (m : ℝ) ^ n * l ^ n * ((m : ℝ) *
        (D e + c * D (Pi.single 0 1)) + (D k - D q)) +
      δ * ((m : ℝ) ^ n * l ^ n) * ((m : ℝ) * (1 + c + Q)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h_log_height_nonneg_2 : 0 ≤ Q := (by positivity : (0 : ℝ) ≤ ‖k‖ + ‖q‖).trans hQ
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h1 : ‖e + Pi.single 0 (c : ℝ)‖ ≤ 1 + c := by
    calc _ ≤ ‖e‖ + ‖(Pi.single 0 (c : ℝ) : Fin 3 → ℝ)‖ := norm_add_le _ _
      _ ≤ 1 + c := by rw [Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg hc0]; linarith
  have hz : ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤ (m : ℝ) * (1 + c + Q) := by
    calc _ ≤ ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ))‖ + ‖k - q‖ := norm_add_le _ _
      _ ≤ (m : ℝ) * (1 + c) + Q * 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm0]
        have := mul_le_mul_of_nonneg_left h1 hm0.le
        linarith [norm_sub_le k q]
      _ ≤ (m : ℝ) * (1 + c) + Q * m := by gcongr
      _ = (m : ℝ) * (1 + c + Q) := by ring
  have hzr : ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤ r * (m * l) := by
    refine hz.trans ?_
    calc (m : ℝ) * (1 + c + Q) ≤ m * (r * l) := mul_le_mul_of_nonneg_left lead_neq_r hm0.le
      _ = r * (m * l) := by ring
  have h2 := (abs_le.1 (hE (m * l) (mul_pos hm0 hl) _ hzr)).2
  rw [show ((m : ℝ) * l) • x + ((m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)) =
      k + (m : ℝ) • (y + Pi.single 0 (c : ℝ)) - q by subst h_y_decomp; simp only [mul_smul, smul_add]; abel] at h2
  simp only [map_add, map_sub, map_smul, smul_eq_mul, continuous_linear_map_single D 0 (c : ℝ)] at h2
  rw [mul_pow, mul_pow, pow_succ, pow_succ] at h2
  have h3 : δ * ((m : ℝ) ^ n * l ^ n) * ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤
      δ * ((m : ℝ) ^ n * l ^ n) * ((m : ℝ) * (1 + c + Q)) :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  linarith

private theorem positivity_under_approximation {n : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x e y : Fin 3 → ℝ}
    {D : (Fin 3 → ℝ) →L[ℝ] ℝ} {δ r l : ℝ}
    (h_applied : ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l →
      |v (l • x + z) - l ^ (n + 1) * v x - l ^ n * D z| ≤ δ * l ^ n * ‖z‖)
    (hδ1 : δ ≤ 1) (l_ne_one : 1 ≤ l) (lead_neq_r : 2 ≤ r * l) (he : ‖e‖ ≤ 1) (h_y_decomp : y = l • x + e)
    (h_l_in_v : 2 * ‖D‖ + 2 < l * v x) :
    0 < v (y - Pi.single 0 l⁻¹) := by
  have h_last_bound_2 : 0 < l := by linarith
  have hz : ‖e - Pi.single 0 l⁻¹‖ ≤ 2 := by
    calc _ ≤ ‖e‖ + ‖(Pi.single 0 l⁻¹ : Fin 3 → ℝ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [Pi.norm_single, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h_last_bound_2)]
        have : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ l_ne_one
        linarith
      _ = 2 := by norm_num
  have h1 := (abs_le.1 (h_applied _ (hz.trans lead_neq_r))).1
  rw [show l • x + (e - Pi.single 0 l⁻¹) = y - Pi.single 0 l⁻¹ by rw [h_y_decomp]; abel, pow_succ] at h1
  have h2 : |D (e - Pi.single 0 l⁻¹)| ≤ ‖D‖ * ‖e - Pi.single 0 l⁻¹‖ := by
    have h := D.le_opNorm (e - Pi.single 0 l⁻¹)
    rwa [Real.norm_eq_abs] at h
  have h3 : 0 ≤ ‖e - Pi.single 0 l⁻¹‖ := norm_nonneg _
  have hL : 0 < l ^ n := pow_pos h_last_bound_2 n
  have hG : 0 ≤ ‖D‖ := norm_nonneg D
  have p1 : 0 ≤ l ^ n * (D (e - Pi.single 0 l⁻¹) + ‖D‖ * ‖e - Pi.single 0 l⁻¹‖) :=
    mul_nonneg hL.le (by linarith [neg_abs_le (D (e - Pi.single 0 l⁻¹))])
  have p2 : δ * ‖e - Pi.single 0 l⁻¹‖ ≤ 1 * 2 := by
    rcases le_or_gt 0 δ with hδ | hδ
    · exact mul_le_mul hδ1 hz h3 zero_le_one
    · have := mul_nonpos_iff.2 (Or.inr ⟨hδ.le, h3⟩); linarith
  have two_pow_le_ack_three : 0 ≤ l ^ n * (2 - δ * ‖e - Pi.single 0 l⁻¹‖) := mul_nonneg hL.le (by linarith)
  have pow_four_le_two_pow : 0 ≤ l ^ n * ‖D‖ * (2 - ‖e - Pi.single 0 l⁻¹‖) := mul_nonneg (by positivity) (by linarith)
  have primrec2_const_second : 0 < l ^ n * (l * v x - 2 * ‖D‖ - 2) := mul_pos hL (by linarith)
  linarith

private theorem fr_bound_via_approximation {n c m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {F R V l L valuation_ratio_condition_valuation_dependent_determinant degree_bound_s iterated_partial_deriv_iterated_derivations_taylor_expansion character_span_and_polynomial_separation h A index_three δ G Q C1 galois_ring_of_integers : ℝ}
    (hδ1 : δ ≤ 1) (complexification_tensor_lift : 1 ≤ L) (h_min_spec : 0 ≤ G) (h_log_height_nonneg_2 : 0 ≤ Q) (h_main_result_2 : 0 ≤ C1) (galois_ring_nonneg : 0 ≤ galois_ring_of_integers)
    (bound_monotone_exponent : F * R ≤ (m : ℝ) ^ n * m * (l * L * V) + (m : ℝ) ^ n * L * ((m : ℝ) * (valuation_ratio_condition_valuation_dependent_determinant + c * degree_bound_s) + (iterated_partial_deriv_iterated_derivations_taylor_expansion - character_span_and_polynomial_separation)) +
      δ * ((m : ℝ) ^ n * L) * ((m : ℝ) * (1 + c + Q)) + δ)
    (ideal_restriction_norm_bound : (m : ℝ) ^ (n + 1) * h - A * m ^ n * index_three ≤ F * R)
    (hlo : L * (c * degree_bound_s - C1 * δ) ≤ h - l * L * V - L * valuation_ratio_condition_valuation_dependent_determinant)
    (corollary_Q : |index_three - L * degree_bound_s| ≤ L * (galois_ring_of_integers * δ)) (hg0 : |degree_bound_s| ≤ G) (nat_degree_le_k : iterated_partial_deriv_iterated_derivations_taylor_expansion - character_span_and_polynomial_separation ≤ G * Q) :
    |F * R - (m : ℝ) ^ (n + 1) * h| ≤ L * ((n : ℝ) ^ n * |A| * (G + galois_ring_of_integers) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1) := by
  have h_mul_le_mul_5 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hP0 : 0 ≤ (m : ℝ) ^ n := by positivity
  have hP : (m : ℝ) ^ n ≤ (n : ℝ) ^ n := pow_le_pow_left₀ (by linarith) hmn' n
  have p_eq_maximal_ideal : (m : ℝ) ^ n * m ≤ (n : ℝ) ^ n * n := mul_le_mul hP hmn' (by linarith) (by positivity)
  rw [pow_succ] at ideal_restriction_norm_bound
  rw [pow_succ (m : ℝ), pow_succ (n : ℝ), abs_le]
  constructor
  · have v2 : |index_three| ≤ L * (G + galois_ring_of_integers) := by
      have h1 : |L * degree_bound_s| ≤ L * G := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ L)]
        exact mul_le_mul_of_nonneg_left hg0 (by linarith)
      have h2 : L * (galois_ring_of_integers * δ) ≤ L * galois_ring_of_integers := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right galois_ring_nonneg hδ1) (by linarith)
      have h3 := abs_sub_abs_le_abs_sub index_three (L * degree_bound_s)
      linarith
    have v1 : |A * (m : ℝ) ^ n * index_three| = |A| * (m : ℝ) ^ n * |index_three| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hP0]
    have v3 : |A| * (m : ℝ) ^ n * |index_three| ≤ |A| * (n : ℝ) ^ n * (L * (G + galois_ring_of_integers)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP (abs_nonneg A)) v2 (abs_nonneg _) (by positivity)
    have bound_g_by_beta_J := le_abs_self (A * (m : ℝ) ^ n * index_three)
    have height_one_spectrum_at_five : 0 ≤ L * ((n : ℝ) ^ n * G * Q) := by positivity
    have v6 : 0 ≤ L * ((n : ℝ) ^ n * n * C1) := by positivity
    have colon_bound_2 : 0 ≤ L * ((n : ℝ) ^ n * n * (1 + c + Q)) := by positivity
    linarith
  · have u1 : 0 ≤ (m : ℝ) ^ n * m * (h - l * L * V - L * valuation_ratio_condition_valuation_dependent_determinant - L * (c * degree_bound_s - C1 * δ)) :=
      mul_nonneg (by positivity) (by linarith)
    have primrec_snd_unpair : 0 ≤ (m : ℝ) ^ n * L * (G * Q - (iterated_partial_deriv_iterated_derivations_taylor_expansion - character_span_and_polynomial_separation)) := mul_nonneg (by positivity) (by linarith)
    have witt_vector_generator_root_height_bounds_3_2 : 0 ≤ ((n : ℝ) ^ n - (m : ℝ) ^ n) * L * G * Q :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) h_min_spec) h_log_height_nonneg_2
    have u4 : 0 ≤ (m : ℝ) ^ n * m * L * C1 * (1 - δ) := mul_nonneg (by positivity) (by linarith)
    have h_snd_bound : 0 ≤ ((n : ℝ) ^ n * n - (m : ℝ) ^ n * m) * L * C1 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h_main_result_2
    have h_inv_pow6_lower : 0 ≤ (1 - δ) * ((m : ℝ) ^ n * m) * L * (1 + c + Q) := mul_nonneg (by positivity) (by positivity)
    have h_u_pow_7_le_one : 0 ≤ ((n : ℝ) ^ n * n - (m : ℝ) ^ n * m) * L * (1 + c + Q) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have h_nonneg_product_18 : 0 ≤ L * ((n : ℝ) ^ n * |A| * (G + galois_ring_of_integers)) := by positivity
    linarith

private theorem final_inequality_chain_valuation_dimension_and_covering_bounds {n : ℕ} {transcendence_cone_data F bounded_degree_nonvanishing S matrix_analyticity_and_symmetric_bounds Pm L K' A' index_degree iterated_partial_deriv_iterated_derivations_taylor_expansion character_span_and_polynomial_separation δ h local_term_lattice_bound l V valuation_ratio_condition_valuation_dependent_determinant degree_bound_s c C1 galois_ring_of_integers Q : ℝ}
    (hF : F = (n + 1) * transcendence_cone_data) (hFn : 0 < transcendence_cone_data) (index_membership : 0 ≤ bounded_degree_nonvanishing) (complexification_tensor_lift : 1 ≤ L) (hδ : 0 < δ) (p_eq_maximal_ideal : 0 ≤ Pm)
    (hMp : 0 ≤ matrix_analyticity_and_symmetric_bounds) (hA' : A' = L * K' / F)
    (h_theta_diff : bounded_degree_nonvanishing * ((index_degree / (n + 1) - δ) / 2) - 2 ^ n * A' * S ≤ local_term_lattice_bound - Pm * matrix_analyticity_and_symmetric_bounds * h / F)
    (hR1 : F * local_term_lattice_bound ≤ Pm * matrix_analyticity_and_symmetric_bounds * (l * L * V) + Pm * L * (matrix_analyticity_and_symmetric_bounds * (valuation_ratio_condition_valuation_dependent_determinant + c * degree_bound_s) + (iterated_partial_deriv_iterated_derivations_taylor_expansion - character_span_and_polynomial_separation)) +
      δ * (Pm * L) * (matrix_analyticity_and_symmetric_bounds * (1 + c + Q)) + δ)
    (hlo : L * (c * degree_bound_s - C1 * δ) ≤ h - l * L * V - L * valuation_ratio_condition_valuation_dependent_determinant)
    (diophantine_approximation_property_holds_integral_extension_auto : L * iterated_partial_deriv_iterated_derivations_taylor_expansion - L * (3 * Q * galois_ring_of_integers * δ) ≤ index_degree) :
    transcendence_cone_data / 2 * bounded_degree_nonvanishing * iterated_partial_deriv_iterated_derivations_taylor_expansion - 2 ^ n * K' * S ≤ Pm * (iterated_partial_deriv_iterated_derivations_taylor_expansion - character_span_and_polynomial_separation) + δ * (Pm * matrix_analyticity_and_symmetric_bounds * C1 + Pm * (matrix_analyticity_and_symmetric_bounds * (1 + c + Q)) + 1 +
      transcendence_cone_data * bounded_degree_nonvanishing * (3 * Q * galois_ring_of_integers) / 2 + F * bounded_degree_nonvanishing / 2) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hF0 : 0 < F := by rw [hF]; positivity
  have m1 := mul_le_mul_of_nonneg_left h_theta_diff hF0.le
  have e1 : F * (bounded_degree_nonvanishing * ((index_degree / (n + 1) - δ) / 2) - 2 ^ n * A' * S) =
      transcendence_cone_data * bounded_degree_nonvanishing * index_degree / 2 - F * bounded_degree_nonvanishing * δ / 2 - 2 ^ n * (L * K') * S := by
    rw [hA', hF]; field_simp
  have e2 : F * (local_term_lattice_bound - Pm * matrix_analyticity_and_symmetric_bounds * h / F) = F * local_term_lattice_bound - Pm * matrix_analyticity_and_symmetric_bounds * h := by field_simp
  have period_matrix_col0 : 0 ≤ Pm * matrix_analyticity_and_symmetric_bounds * (h - l * L * V - L * valuation_ratio_condition_valuation_dependent_determinant - L * (c * degree_bound_s - C1 * δ)) :=
    mul_nonneg (mul_nonneg p_eq_maximal_ideal hMp) (by linarith)
  have period_matrix_col1 : 0 ≤ transcendence_cone_data * bounded_degree_nonvanishing / 2 * (index_degree - (L * iterated_partial_deriv_iterated_derivations_taylor_expansion - L * (3 * Q * galois_ring_of_integers * δ))) :=
    mul_nonneg (by positivity) (by linarith)
  have weight_vector_root_height_bounds_3_3 : 0 ≤ δ * (L - 1) * (1 + F * bounded_degree_nonvanishing / 2) := mul_nonneg (mul_nonneg hδ.le (by linarith)) (by positivity)
  have key : L * (transcendence_cone_data / 2 * bounded_degree_nonvanishing * iterated_partial_deriv_iterated_derivations_taylor_expansion - 2 ^ n * K' * S) ≤ L * (Pm * (iterated_partial_deriv_iterated_derivations_taylor_expansion - character_span_and_polynomial_separation) + δ * (Pm * matrix_analyticity_and_symmetric_bounds * C1 +
      Pm * (matrix_analyticity_and_symmetric_bounds * (1 + c + Q)) + 1 + transcendence_cone_data * bounded_degree_nonvanishing * (3 * Q * galois_ring_of_integers) / 2 + F * bounded_degree_nonvanishing / 2)) := by
    linarith only [m1, e1, e2, hR1, period_matrix_col0, period_matrix_col1, weight_vector_root_height_bounds_3_3]
  exact le_of_mul_le_mul_left key (by linarith)

private theorem dot_product_lower_bound {k b g : Fin 3 → ℝ} {L ε : ℝ} (hb : ∀ i, |b i - L * g i| ≤ ε) :
    L * ∑ i, k i * g i - 3 * ‖k‖ * ε ≤ k ⬝ᵥ b := by
  have log_height_bound : ∀ i, L * (k i * g i) - ‖k‖ * ε ≤ k i * b i := by
    intro i
    have h2 : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm k i
    have h3 : |k i * (b i - L * g i)| ≤ ‖k‖ * ε := by
      rw [abs_mul]; exact mul_le_mul h2 (hb i) (abs_nonneg _) (norm_nonneg _)
    have h4 := neg_abs_le (k i * (b i - L * g i))
    have h5 : k i * (b i - L * g i) = k i * b i - L * (k i * g i) := by ring
    linarith
  simp only [dotProduct, Fin.sum_univ_three]
  linarith [log_height_bound 0, log_height_bound 1, log_height_bound 2]
private theorem linear_map_expand_in_basis (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (k : Fin 3 → ℝ) :
    D k = ∑ i, k i * D (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single k]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => continuous_linear_map_single D i (k i)

private theorem main_diophantine_inequality_valuation_dimension_and_covering_bounds (hdiff : finite_difference_inequality) {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q : Fin 3 → ℝ} {A : ℝ}
    (hx : 0 < v x) (hd : DifferentiableAt ℝ v x) (hom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z)
    (H : ∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) →
      ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
      v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
      h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
      ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
        (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
        ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η)
    {G Q C1 galois_ring_of_integers K' : ℝ} (hG : G = ‖fderiv ℝ v x‖) (hQ : Q = ‖k‖ + ‖q‖) (spectrum_map_comp_2 : C1 = (1 + c) * (G + 4))
    (implication_chain_2 : galois_ring_of_integers = 2 + c + C1) (hK' : K' = (n : ℝ) ^ n * |A| * (G + galois_ring_of_integers) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1) {M : ℕ} (hM : n ≤ M) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (n.factorial : ℝ) / 2 * M.choose n * fderiv ℝ v x k - 2 ^ n * K' * ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤
      ((M : ℝ) + 1) ^ n * (fderiv ℝ v x k - fderiv ℝ v x q) + δ * (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * galois_ring_of_integers) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) := by
  set D := fderiv ℝ v x with hD
  have h_min_spec : 0 ≤ G := hG ▸ norm_nonneg _
  have h_log_height_nonneg_2 : 0 ≤ Q := by rw [hQ]; positivity
  have h_main_result_2 : 0 ≤ C1 := by rw [spectrum_map_comp_2]; positivity
  have galois_ring_nonneg : 0 ≤ galois_ring_of_integers := by rw [implication_chain_2]; positivity
  obtain ⟨r, hr, hE⟩ := homogeneous_approximation_bound hd hom hδ
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min r 1 / 2 := ⟨_, rfl⟩
  have g_nonzero_tau : 0 < τ := by rw [hτ]; exact half_pos (lt_min hr one_pos)
  obtain ⟨l, hl⟩ : ∃ l : ℝ,
      l = max (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)) + 1 := ⟨_, rfl⟩
  have defect_bound_2 := le_max_left (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x))
  have h_le_max_right_2 := le_max_right (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x))
  have le_max_left_one := le_max_left (1 : ℝ) (1 / (τ * δ))
  have h_le_max_right_3 := le_max_right (1 : ℝ) (1 / (τ * δ))
  have h_le_max_left := le_max_left (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)
  have h_le_max_right := le_max_right (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)
  have l_ne_one : 1 ≤ l := by rw [hl]; linarith only [defect_bound_2, le_max_left_one]
  have h_last_bound_2 : 0 < l := by linarith
  have h_choice_5 : 1 ≤ min r 1 / 2 * l * δ := by
    rw [← hτ]
    have h1 : 1 / (τ * δ) < l := by rw [hl]; linarith only [defect_bound_2, h_le_max_right_3]
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith only [h1]
  have lead_neq_r : 2 * (1 + c + Q) ≤ r * l := by
    have h1 : 2 * (1 + c + Q) / r < l := by rw [hl]; linarith only [h_le_max_right_2, h_le_max_left]
    rw [div_lt_iff₀ hr] at h1
    linarith only [h1]
  have h_l_in_v : 2 * ‖D‖ + 2 < l * v x := by
    have h1 : (2 * G + 2) / v x < l := by rw [hl]; linarith only [h_le_max_right_2, h_le_max_right]
    rw [div_lt_iff₀ hx] at h1
    rw [← hG]
    linarith only [h1]
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℤ, w = fun i => ⌈l * x i⌉ := ⟨_, rfl⟩
  have hy : ‖(fun i => (w i : ℝ)) - l • x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [hw, Real.norm_eq_abs]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> linarith [Int.le_ceil (l * x i), Int.ceil_lt_add_one (l * x i)]
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → ℝ, e = (fun i => (w i : ℝ)) - l • x := ⟨_, rfl⟩
  have h_y_decomp : (fun i => (w i : ℝ)) = l • x + e := by rw [he]; abel
  rw [← he] at hy
  have rl_ge_two : 2 ≤ r * l := by linarith only [lead_neq_r, h_log_height_nonneg_2, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hpos := positivity_under_approximation (hE l h_last_bound_2) hδ1 l_ne_one rl_ge_two hy h_y_decomp h_l_in_v
  obtain ⟨h, h', b', b, hb1, hb2, h_growth_bound_18, h_vanishing_lift, h5⟩ := H w l⁻¹ (inv_pos.2 h_last_bound_2) hpos
  obtain ⟨hlo, -, main_hypothesis_chain_two_unconditional⟩ := approximation_error_bounds_pi_single_norm_and_approximation_bounds (n := n) hδ hδ1 hr l_ne_one h_choice_5 (by linarith only [lead_neq_r, h_log_height_nonneg_2])
    (hE l h_last_bound_2) (by rw [← he]; exact hy) hb1 hb2 h_growth_bound_18 h_vanishing_lift
  rw [← he, pow_succ', ← hG, ← spectrum_map_comp_2] at hlo
  rw [← hG, ← spectrum_map_comp_2, ← implication_chain_2] at main_hypothesis_chain_two_unconditional
  obtain ⟨R, h_main_apply, hRb, h_transform_set⟩ := h5 (M + 1) δ hδ
  have prime_le_pb : ‖k‖ + ‖q‖ ≤ Q := hQ.ge
  have sum_le_r_times_l : 1 + c + Q ≤ r * l := by linarith only [lead_neq_r, h_log_height_nonneg_2, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have nat_degree_le_k : D k - D q ≤ G * Q := by
    have h1 : |D (k - q)| ≤ ‖D‖ * ‖k - q‖ := by simpa [Real.norm_eq_abs] using D.le_opNorm (k - q)
    have h2 : ‖k - q‖ ≤ Q := (norm_sub_le k q).trans prime_le_pb
    rw [map_sub, ← hG] at h1
    have := mul_le_mul_of_nonneg_left h2 h_min_spec
    linarith [le_abs_self (D k - D q)]
  have hg0 : |D (Pi.single 0 1)| ≤ G := by
    have h1 : |D (Pi.single 0 1)| ≤ ‖D‖ * ‖(Pi.single 0 1 : Fin 3 → ℝ)‖ := by
      simpa [Real.norm_eq_abs] using D.le_opNorm (Pi.single 0 1)
    rw [Pi.norm_single, norm_one, mul_one, ← hG] at h1
    exact h1
  have complexification_tensor_lift : 1 ≤ l ^ n := one_le_pow₀ l_ne_one
  have hFn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hF : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by push_cast [Nat.factorial_succ]; ring
  have h_norm_pos_7 : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = l ^ n * K' / (n + 1).factorial := ⟨_, rfl⟩
  have h_analytic : ∀ m ∈ Set.Icc 1 n, |R m - (m : ℝ) ^ (n + 1) * h / (n + 1).factorial| ≤ A' := by
    rintro m ⟨hm1, hmn⟩
    have bound_monotone_exponent := (h_transform_set m (by omega)).trans (add_le_add (approximation_error_bound_valuation_dimension_and_covering_bounds (D := D) hE hδ h_last_bound_2 hy prime_le_pb sum_le_r_times_l h_y_decomp hm1) le_rfl)
    have hb := fr_bound_via_approximation hm1 hmn hδ1 complexification_tensor_lift h_min_spec h_log_height_nonneg_2 h_main_result_2 galois_ring_nonneg bound_monotone_exponent (hRb m hm1) hlo (main_hypothesis_chain_two_unconditional 0) hg0 nat_degree_le_k
    rw [← hK'] at hb
    rw [hA', show R m - (m : ℝ) ^ (n + 1) * h / (n + 1).factorial =
      ((n + 1).factorial * R m - (m : ℝ) ^ (n + 1) * h) / (n + 1).factorial by field_simp,
      abs_div, abs_of_pos h_norm_pos_7]
    exact div_le_div_of_nonneg_right hb h_norm_pos_7.le
  have h_theta_diff := (hdiff n R).2 h (k ⬝ᵥ b / (n + 1) - δ) A' M h_main_apply h_analytic
  have hR1 := (h_transform_set (M + 1) le_rfl).trans
    (add_le_add (approximation_error_bound_valuation_dimension_and_covering_bounds (D := D) hE hδ h_last_bound_2 hy prime_le_pb sum_le_r_times_l h_y_decomp (Nat.le_add_left 1 M)) le_rfl)
  push_cast at hR1 h_theta_diff
  rw [pow_succ] at h_theta_diff
  have diophantine_approximation_property_holds_integral_extension_auto : l ^ n * D k - l ^ n * (3 * Q * galois_ring_of_integers * δ) ≤ k ⬝ᵥ b := by
    have h1 := dot_product_lower_bound (k := k) (g := fun i => D (Pi.single i 1)) main_hypothesis_chain_two_unconditional
    rw [← linear_map_expand_in_basis D k] at h1
    have h2 : 3 * ‖k‖ * (l ^ n * (galois_ring_of_integers * δ)) ≤ l ^ n * (3 * Q * galois_ring_of_integers * δ) := by
      have : ‖k‖ ≤ Q := by linarith only [prime_le_pb, norm_nonneg q]
      have h3 : 0 ≤ l ^ n * (galois_ring_of_integers * δ) := by positivity
      have := mul_le_mul_of_nonneg_right this h3
      linarith
    linarith
  exact final_inequality_chain_valuation_dimension_and_covering_bounds hF hFn (Nat.cast_nonneg _) complexification_tensor_lift hδ (by positivity) (by positivity) hA' h_theta_diff hR1 hlo diophantine_approximation_property_holds_integral_extension_auto

private theorem homogeneous_function_fderiv_bound (hdiff : finite_difference_inequality) {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q : Fin 3 → ℝ} {A : ℝ}
    (hx : 0 < v x) (hd : DifferentiableAt ℝ v x) (hom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z)
    (H : ∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) →
      ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
      v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
      h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
      ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
        (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
        ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η) :
    ∃ K : ℝ, ∀ M : ℕ, n ≤ M → (n.factorial : ℝ) / 2 * M.choose n * fderiv ℝ v x k -
      K * ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤ ((M : ℝ) + 1) ^ n * fderiv ℝ v x (k - q) := by
  obtain ⟨G, hG⟩ : ∃ G, G = ‖fderiv ℝ v x‖ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ‖k‖ + ‖q‖ := ⟨_, rfl⟩
  obtain ⟨C1, spectrum_map_comp_2⟩ : ∃ C1 : ℝ, C1 = (1 + c) * (G + 4) := ⟨_, rfl⟩
  obtain ⟨galois_ring_of_integers, implication_chain_2⟩ : ∃ galois_ring_of_integers : ℝ, galois_ring_of_integers = 2 + c + C1 := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = (n : ℝ) ^ n * |A| * (G + galois_ring_of_integers) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1 := ⟨_, rfl⟩
  refine ⟨2 ^ n * K', fun M hM => ?_⟩
  have reduce_polynomial_identity_to_S := fun (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) =>
    main_diophantine_inequality_valuation_dimension_and_covering_bounds hdiff hx hd hom H hG hQ spectrum_map_comp_2 implication_chain_2 hK' hM hδ hδ1
  have h_nonneg_product_14 : 0 ≤ (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * galois_ring_of_integers) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) := by rw [implication_chain_2, spectrum_map_comp_2, hQ, hG]; positivity
  generalize (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * galois_ring_of_integers) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) = continuous_derivation_structure at reduce_polynomial_identity_to_S h_nonneg_product_14
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  have hδ : 0 < min 1 (θ / (continuous_derivation_structure + 1)) := lt_min one_pos (by positivity)
  have v_le_bound_expr := reduce_polynomial_identity_to_S _ hδ (min_le_left _ _)
  have h_j_bound_5 : min 1 (θ / (continuous_derivation_structure + 1)) * continuous_derivation_structure ≤ θ := by
    calc min 1 (θ / (continuous_derivation_structure + 1)) * continuous_derivation_structure ≤ θ / (continuous_derivation_structure + 1) * (continuous_derivation_structure + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) h_nonneg_product_14 (by positivity)
      _ = θ := by field_simp
  rw [map_sub]
  linarith

theorem main_theorem_17 : order_prop_4_section_nonvanishing := by
  intro hdiff n c v x k q A _ hx hd hom H
  obtain ⟨K, hK⟩ := homogeneous_function_fderiv_bound hdiff hx hd hom H
  have := factorial_binomial_inequality_bound hK
  simp only [map_sub, map_smul, smul_eq_mul] at this ⊢
  linarith

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
