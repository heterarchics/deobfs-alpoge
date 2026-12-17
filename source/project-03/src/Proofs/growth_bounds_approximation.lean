import Proofs.rational_function_persistence
import Proofs.integral_basis_log_bound
import Proofs.canonical_height_bounds

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open NumberField Module bounded_height_framework.V.number_field_p_adic_transfer bounded_height_framework.V.number_field_p_adic_transfer.height_bounds_and_polynomial_evaluation bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

private theorem iterate_le_under_growth_condition {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (x : ℕ) : x ≤ G x := by
  have h1 : x ≤ a + x + 2 := by omega
  have h2 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (by positivity) _
  exact h1.trans (h2.trans (hG.2 x))

private theorem iterate_j_le_under_growth_condition {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (j x : ℕ) :
    x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (iterate_le_under_growth_condition hG _)

private theorem lower_bound_gprime_quartic {a : ℕ} {G G' : ℕ → ℕ} (h : matrix_reduction_relation a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have hG := h.1
  have h1 : 3 * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
  have h2 : (n + 2) ^ 8 ≤ (a + n + 2) ^ (a + 10) ^ 2 :=
    (Nat.pow_le_pow_left (by omega) 8).trans
      (Nat.pow_le_pow_right (by omega)
        ((by norm_num : 8 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)))
  have h3 : G n ≤ G^[9] n := by
    rw [Function.iterate_succ_apply]
    exact iterate_j_le_under_growth_condition hG 8 _
  calc 81 * (n + 1) ^ 4 = (3 * (n + 1)) ^ 4 := by ring
    _ ≤ ((n + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
    _ = (n + 2) ^ 8 := by ring
    _ ≤ G' n := h2.trans ((hG.2 n).trans (h3.trans (h.2 n)))

private theorem approximation_in_number_field_ring (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      log_house y ≤ negation_vector m + (2 * (d : ℝ) * (cubic_degree_bound_bounded_height_framework d : ℝ) + d) * discr_log_bound_height_bound_monomial_system F := by
  have f_is_additive := height_function_axioms_number_field_p_adic_transfer_3
  obtain ⟨θ, f, Δ, co, hT⟩ := integral_basis_existence_height_bounds_and_polynomial_evaluation F d hd
  have hD : 1 ≤ discr_log_bound_height_bound_monomial_system F := unit_lower_bound f_is_additive
  have hK : log_house θ ≤ (cubic_degree_bound_bounded_height_framework d : ℝ) * discr_log_bound_height_bound_monomial_system F := hT.hθ
  have hΔ : negation_vector Δ ≤ (cubic_degree_bound_bounded_height_framework d : ℝ) * discr_log_bound_height_bound_monomial_system F := hT.negation_vector_bound_5
  have h_delta_m_ne_zero : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have h_ne_zero_right : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := height_mul_lower_bound_height_bounds_and_polynomial_evaluation f_is_additive y h_ne_zero_right
  rw [hd, height_int_eq_abs f_is_additive] at h1
  have log_height_bound_2 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      log_house ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ negation_vector Δ + negation_vector m + d * log_house θ := by
    intro a _
    have r1 := height_zsmul_le_add f_is_additive (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : negation_vector (co x a % (Δ * m)) ≤ negation_vector (Δ * m) := by
      apply log_bound_monotone
      have hn := Int.emod_nonneg (co x a) h_delta_m_ne_zero
      have hl := Int.emod_lt (co x a) h_delta_m_ne_zero
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have real_inequality_convexity := log_height_mul_le_add_gaussian_theta_transformations_3 Δ m
    have zmod4_eval_ring_hom := log_house_pow_le f_is_additive θ a
    have etale_lifting_2 : (a : ℝ) * log_house θ ≤ d * log_house θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive θ)
    linarith
  have hB : 0 ≤ negation_vector Δ + negation_vector m + d * log_house θ := by
    have := valuation_nonneg_witt_vector_weight_filtration Δ; have := valuation_nonneg_witt_vector_weight_filtration m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive θ)
    linarith
  have h2 := height_sum_bound_p_adic_valuation_height_identities_2 f_is_additive Finset.univ _ hB log_height_bound_2
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have moller_column_decomposition : ((d : ℝ) - 1) * negation_vector Δ ≤ d * negation_vector Δ := by nlinarith [valuation_nonneg_witt_vector_weight_filtration Δ]
  have h_log_le_linear : (d : ℝ) * negation_vector Δ ≤ d * ((cubic_degree_bound_bounded_height_framework d : ℝ) * discr_log_bound_height_bound_monomial_system F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h_log_bound_29 : (d : ℝ) * log_house θ ≤ d * ((cubic_degree_bound_bounded_height_framework d : ℝ) * discr_log_bound_height_bound_monomial_system F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h_finrank_pos_5 : (d : ℝ) ≤ d * discr_log_bound_height_bound_monomial_system F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem quartic_bound_on_degree_expression_number_field_approximation_and_witt_vectors (d : ℕ) :
    2 * (d : ℝ) * (cubic_degree_bound_bounded_height_framework d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 := by
  simp only [cubic_degree_bound_bounded_height_framework]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

theorem hypothesis_bundle_number_field_approximation_and_witt_vectors.main_theorem_27 : induction_scheme_wrapper_number_field_approximation_and_witt_vectors approximate_divisibility := by
  intro a G G' h F _ _ x m hm
  obtain ⟨y, hy, hle⟩ := approximation_in_number_field_ring _ F rfl x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ discr_log_bound_height_bound_monomial_system F := zero_le_one.trans (unit_lower_bound height_function_axioms_number_field_p_adic_transfer_3)
  have h1 := quartic_bound_on_degree_expression_number_field_approximation_and_witt_vectors (finrank ℚ F)
  have h2 : (81 * ((finrank ℚ F : ℝ) + 1) ^ 4) ≤ G' (finrank ℚ F) := by
    exact_mod_cast lower_bound_gprime_quartic h (finrank ℚ F)
  gcongr
  exact h1.trans h2

end bounded_height_framework.V.four_distinct_indices
