import Proofs.matrix_mixing_variance

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open bounded_height_framework.schanuel_constants_2 (OpSubgroupStructure trace_norm_weight inv_sq scaled_lambda sc_bound_coefficient)

namespace inductive_step_insertion

private theorem scalar_mul_preserves_height {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (g : equiv_relabeling_as_monodromy_matrix) (x : W.M.F) : p_adic_norm_formula (g • x) = p_adic_norm_formula x := by
  rw [p_adic_norm_formula, p_adic_norm_formula, ← dist_smul g x 0, smul_zero_eq_zero_indexed_family_kernel_3]

private theorem height_bound_from_measure {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {y : M.F} {R : ℝ} (hR : 0 ≤ R)
    (h : step_function_periodic_bounded y 1 R) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ⌊R⌋₊ := by
  obtain ⟨hm, top, bot⟩ := h
  have step : ∀ a, y.step a = y.step (⌈a⌉ : ℤ) := fun a => by simpa using hm a
  have fl : ((⌊R⌋₊ : ℕ) : ℝ) = ((⌊R⌋ : ℤ) : ℝ) := by
    rw [← Int.natCast_floor_eq_floor hR]; rfl
  refine ⟨step, ?_, bot _ ?_⟩
  · rw [← top, step (-R), step (-((⌊R⌋₊ : ℕ) : ℝ)), fl, Int.ceil_neg, Int.ceil_neg, Int.floor_intCast]
  · exact Nat.lt_floor_add_one R

private def onepoint_image_finset_probabilistic_independence_bounds {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (boolean_component_weight : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z a) (R a)) : matrix_step_filtration_foundations.matrix_step_function_data_structure M k where
  g a := matrix_map_int_to_ring K !![1, -(v a : ℤ); 0, 1]
  det a := by simp [matrix_map_int_to_ring, Matrix.det_fin_two]
  reduced_matrix_construction a b h e := h (boolean_component_weight (by simpa [matrix_map_int_to_ring] using e.symm))
  z := z
  R := R
  int := hz

private theorem char_p_injective_from_nondiv {K : Type} [Field K] (p : ℕ) [CharP K p] {k : ℕ} {v : Fin k → ℕ}
    (h : ∀ a b, a ≠ b → ¬ (p : ℤ) ∣ (v a : ℤ) - v b) : Function.Injective fun a => ((v a : ℤ) : K) :=
  fun a b e => by
    by_contra hab
    refine h a b hab ((CharP.intCast_eq_zero_iff K p _).1 ?_)
    push_cast
    exact sub_eq_zero.2 (by exact_mod_cast e)

private theorem shevem_param_nonvanishing {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (boolean_component_weight : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z a) (R a)) {x : ℤ} (hx : ∀ a, ((x - v a : ℤ) : K) ≠ 0) :
    (onepoint_image_finset_probabilistic_independence_bounds v boolean_component_weight z R hz).bounded_prime_predicate ((x : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun a => by
    have := hx a
    push_cast at this
    simpa [onepoint_image_finset_probabilistic_independence_bounds, matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, matrix_map_int_to_ring, sub_eq_add_neg] using this⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {analytic_continuation_data : alg_closure_zmod_p_probabilistic_independence_bounds p} {n k : ℕ} {lam η : ℝ}

private theorem dist_bound_shevem_eval (S : dense_embedding_data analytic_continuation_data n lam η) {v : Fin k → ℕ}
    (boolean_component_weight : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p))) (z : Fin k → analytic_continuation_data.M.F) (R : Fin k → ℕ)
    (hz : ∀ a, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z a) (R a)) (h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0) (y : Fin k → S.W.M.F) :
    dist ((onepoint_image_finset_probabilistic_independence_bounds v boolean_component_weight z R hz).box_sum_over_finite_set (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))))
      (S.core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p (fun a => (v a : ℤ)) y 0)) ≤ ∑ a, dist (z a) (S.core_morphism_map (y a)) := by
  set D := onepoint_image_finset_probabilistic_independence_bounds v boolean_component_weight z R hz
  have hQ : D.bounded_prime_predicate (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) :=
    shevem_param_nonvanishing v boolean_component_weight z R hz fun a => by simpa using h0 a
  have hg : ∀ a, D.g a = matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations ((((v a : ℤ) : AlgebraicClosure (ZMod p))) : OnePoint _) := fun a => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, onepoint_image_finset_probabilistic_independence_bounds, matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations, matrix_map_int_to_ring]
  have e : D.box_sum_over_finite_set (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) =
      one_point_weighted_sum_probabilistic_independence_bounds p (fun a => (v a : ℤ)) D.z 0 := by
    rw [weighted_sum_equals_height p boolean_component_weight analytic_continuation_data.mass D hg, ← D.step_id_on_valid hQ, Int.cast_one]
  rw [e, dense_embedding_data.core_morphism_map, ← sum_commutes_with_module_hom p boolean_component_weight]
  exact lipschitz_bound_probabilistic_independence_bounds p boolean_component_weight _ _ 0

private def injective_construction {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (v : Fin k → ℕ) (H : ℕ)
    (hg : ∀ a, E.g a = matrix_map_int_to_ring ℚ !![1, -(v a : ℤ); 0, 1]) (hf : ∀ a, A.finite_step_range_condition (E.z a)) (hH : ∀ a, v a ≤ H)
    (h1 : 1 ≤ H) : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k where
  tomatrix_step_function_data_structure := E
  parameterized_level_map a := !![1, -(v a : ℤ); 0, 1]
  cast := hg
  one a := by simp [Matrix.det_fin_two]
  fin := hf
  H := H
  bound a := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := hH a
    fin_cases i <;> fin_cases j <;> simp <;> omega

private theorem rat_approximation_from_shevem {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} (hA : d.good_curve_structure C) {k R₀ : ℕ} (hk : 0 < k)
    (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (eval_linear_fiber_at_infinity : E.bounded_prime_predicate (imag_det_def (0, 1))) (hR : ∀ a, E.R a = R₀) {B L μ : ℝ}
    (hD : ∀ a, d.D (E.z a) ≤ B) (hμ : ∀ a, (E.z a).step_mean = μ) (d_pow_ineq : |μ| ≤ 2)
    (hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * E.H * (k * R₀)) ≤ k * L) :
    IsRat d ((k : ℝ≥0)⁻¹ • E.box_sum_over_finite_set (imag_det_def (0, 1))).is_rat_of (R₀ + 2) (B + L) ∧
      ((k : ℝ≥0)⁻¹ • E.box_sum_over_finite_set (imag_det_def (0, 1))).step_mean = μ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ne : imag_det_def (0, 1) ≠ 0 := eval_linear_fiber_at_infinity.1
  have is_real_vector : (E.is_real_vector : ℝ) = k * R₀ := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, hR]
  have fib := E.step_id_on_valid eval_linear_fiber_at_infinity
  have mean : ((k : ℝ≥0)⁻¹ • E.box_sum_over_finite_set (imag_det_def (0, 1))).step_mean = μ := by
    rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, ← fib, matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum _ ne]
    simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have range : step_function_threshold_probabilistic_independence_bounds ((k : ℝ≥0)⁻¹ • E.box_sum_over_finite_set (imag_det_def (0, 1))) R₀ := by
    have := (weight_data_structure_analytic_structural_axioms.integrality_transfer (E.bound_at_infinity ne)).smul (k : ℝ≥0)⁻¹
    rw [fib] at this
    convert this using 1
    rw [is_real_vector]
    push_cast
    field_simp
  have fin := (matroid_structure_entropy_decomposition_determinant_3.field_element_property E.tomatrix_step_function_data_structure E.fin (imag_det_def (0, 1))).smul (k : ℝ≥0)⁻¹
  refine ⟨(IsRat.is_rat_of hA fin range).mono (by rw [mean]; linarith) ?_, mean⟩
  have height_of_finite_family_nonneg : ht ((0 : ℤ), (1 : ℤ)) = 0 := by simp [ht]
  have h₁ := hA.elliptic_height E (0, 1) (isCoprime_zero_left.2 isUnit_one) eval_linear_fiber_at_infinity
  have hs : d.D ((k : ℝ≥0)⁻¹ • E.box_sum_over_finite_set (imag_det_def (0, 1))) = (k : ℝ)⁻¹ * d.D (E.box_sum_over_finite_set (imag_det_def (0, 1))) := by
    simpa using d.D_smul_eq (k : ℝ≥0)⁻¹ 0 (E.box_sum_over_finite_set (imag_det_def (0, 1)))
  have hsum : ∑ a, d.D (E.z a) ≤ k * B := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ B fun a _ => hD a
  rw [height_of_finite_family_nonneg, is_real_vector] at h₁
  rw [hs, inv_mul_le_iff₀ hk']
  nlinarith

private theorem exists_prime_avoiding_divisibility {C₀ : ℕ} {J ε V : ℝ} {k : ℕ} {v : Fin k → ℕ} (boolean_component_weight : Function.Injective v)
    (cons_le_sum_pairs : ∀ a, 1 ≤ v a) (hV : ∀ a, (v a : ℝ) ≤ V) (nonvanishing_log_representation : 2 * Real.log V ≤ ε * prime_count_in_interval C₀ J) (hε : 0 ≤ ε) :
    weight_exception_sum_bound ((k * k + k) * ε) fun p : product_dimension_structure C₀ J =>
      (∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := by
  have h_log_abs_bound : ∀ m : ℤ, m ≠ 0 → |(m : ℝ)| ≤ V → 2 * Real.log |(m : ℝ)| ≤ ε * prime_count_in_interval C₀ J := fun m hm h =>
    le_trans (by gcongr) nonvanishing_log_representation
  have pair : ∀ a b : Fin k, weight_exception_sum_bound ε fun p : product_dimension_structure C₀ J => a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b := fun a b => by
    by_cases hab : a = b
    · exact weight_exception_sum_bound.ramsey_of_always hε fun _ h => absurd hab h
    have hm : (v a : ℤ) - v b ≠ 0 := sub_ne_zero.2 fun e => hab (boolean_component_weight (by exact_mod_cast e))
    refine (weight_exception_sum_bound.dense_non_divisibility hm (h_log_abs_bound _ hm ?_)).mono le_rfl fun _ h _ => h
    have h₁ := hV a
    have h₂ := hV b
    have h₃ : (1 : ℝ) ≤ v a := by exact_mod_cast cons_le_sum_pairs a
    have h₄ : (1 : ℝ) ≤ v b := by exact_mod_cast cons_le_sum_pairs b
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have one : ∀ a : Fin k, weight_exception_sum_bound ε fun p : product_dimension_structure C₀ J => ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := fun a => by
    have hm : (v a : ℤ) ≠ 0 := by have := cons_le_sum_pairs a; omega
    refine weight_exception_sum_bound.dense_non_divisibility hm (h_log_abs_bound _ hm ?_)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hV a
  refine ((weight_exception_sum_bound.dense_finite_intersection_almost_every_prime_density fun a => weight_exception_sum_bound.dense_finite_intersection_almost_every_prime_density (pair a)).tower_le_prod (weight_exception_sum_bound.dense_finite_intersection_almost_every_prime_density one)).mono (le_of_eq (by ring))
    fun p h => ⟨fun a b => h.1 a b, h.2⟩

private theorem expectation_congr_fin {N N' : ℕ} (h : N = N') (F : ℕ → ℝ) :
    (𝔼 t : Fin N, F t) = 𝔼 t : Fin N', F t := by
  subst h
  rfl

private theorem log_bound_from_power {x J t : ℝ} (hx : 0 ≤ x) (h : x ≤ J ^ 11) (left_kernel_of_one_minus_eps : 1 ≤ J) (ht : Real.log J ≤ t) :
    Real.log x ≤ 11 * t := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (Real.log_nonneg left_kernel_of_one_minus_eps).trans ht
  · calc Real.log x ≤ Real.log (J ^ 11) := Real.log_le_log hx h
      _ = 11 * Real.log J := by rw [Real.log_pow]; norm_num
      _ ≤ 11 * t := by linarith

private theorem polynomial_inequality_main {C t l k R₀ X : ℝ} (C0 : 0 ≤ C) (hC : 198 * C ≤ t) (t1 : 1 ≤ t) (drop_prefix_x : t ^ 6 ≤ l)
    (kappa_injective : 0 ≤ k) (hk : k ≤ 2 * l) (pair_relation_def : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2) (hX : Real.log X ≤ 11 * t) :
    C * (k * R₀) ^ 2 * Real.log X ≤ k * l ^ 4 := by
  have t0 : 0 ≤ t := by linarith
  have p_adic_prime_nonzero : 0 ≤ l := le_trans (by positivity) drop_prefix_x
  calc C * (k * R₀) ^ 2 * Real.log X ≤ C * (k * R₀) ^ 2 * (11 * t) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = k * (11 * C * (k * R₀ ^ 2 * t)) := by ring
    _ ≤ k * (11 * C * ((2 * l) * (3 * l * t ^ 2) ^ 2 * t)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) kappa_injective
        refine mul_le_mul_of_nonneg_right (mul_le_mul hk (pow_le_pow_left₀ pair_relation_def hR 2) (by positivity) (by positivity)) t0
    _ = k * ((198 * C) * (l ^ 3 * t ^ 5)) := by ring
    _ ≤ k * (t * (l ^ 3 * t ^ 5)) := by gcongr
    _ = k * (l ^ 3 * t ^ 6) := by ring
    _ ≤ k * (l ^ 3 * l) := by gcongr
    _ = k * l ^ 4 := by ring

private theorem product_bound_by_power_shevem_param_height_bounds {t l J H k R₀ : ℝ} (t1 : 1 ≤ t) (drop_prefix_x : t ^ 6 ≤ l) (choice_H_plus_one_le_2_b : 10 ^ 6 ≤ l) (h_ideal_le_bound : l ^ 20 ≤ J)
    (hH : H ≤ 9 * J ^ 10) (kappa_injective : 0 ≤ k) (hk : k ≤ 2 * l) (pair_relation_def : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2) :
    2 * H * (k * R₀) ≤ J ^ 11 := by
  have t0 : 0 ≤ t := by linarith
  have p_adic_prime_nonzero : 0 ≤ l := by linarith
  have t2 : t ^ 2 ≤ l := le_trans (pow_le_pow_right₀ t1 (by norm_num)) drop_prefix_x
  have h_k_le_d : k * R₀ ≤ 6 * l ^ 3 := by
    calc k * R₀ ≤ (2 * l) * (3 * l * t ^ 2) := mul_le_mul hk hR pair_relation_def (by positivity)
      _ = 6 * l ^ 2 * t ^ 2 := by ring
      _ ≤ 6 * l ^ 2 * l := by gcongr
      _ = 6 * l ^ 3 := by ring
  have choice_cp_log_q_bound : 108 * l ^ 3 ≤ J := by
    calc 108 * l ^ 3 ≤ l * l ^ 3 := by gcongr; linarith
      _ = l ^ 4 := by ring
      _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ J := h_ideal_le_bound
  calc 2 * H * (k * R₀) ≤ 2 * (9 * J ^ 10) * (6 * l ^ 3) := by gcongr
    _ = J ^ 10 * (108 * l ^ 3) := by ring
    _ ≤ J ^ 10 * J := by gcongr
    _ = J ^ 11 := by ring

private theorem log_J_bound_by_inverse_power_N {t l J N : ℝ} (drop_prefix_x : t ≤ l) (choice_H_plus_one_le_2_b : 10 ^ 6 ≤ l) (h_ideal_le_bound : l ^ 20 ≤ J) (expanded_bound_sq_le_log : Real.log J ≤ t)
    (hN : J ^ 9 ≤ N) : 2 * Real.log (J ^ 11) ≤ l⁻¹ ^ 7 * N := by
  have p_adic_prime_nonzero : 0 < l := by linarith
  have galois_sum_bound : 1 ≤ J := (one_le_pow₀ (by linarith)).trans h_ideal_le_bound
  rw [Real.log_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have nonvanishing_log_representation : Real.log J ≤ l := expanded_bound_sq_le_log.trans drop_prefix_x
  calc 2 * ((11 : ℕ) * Real.log J) * l ^ 7 ≤ 22 * l * l ^ 7 := by
        push_cast
        have := mul_le_mul_of_nonneg_right nonvanishing_log_representation (pow_nonneg p_adic_prime_nonzero.le 7)
        linarith
    _ ≤ l * l * l ^ 7 := by gcongr; linarith
    _ = l ^ 9 := by ring
    _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ J := h_ideal_le_bound
    _ ≤ J ^ 9 := le_self_pow₀ galois_sum_bound (by norm_num)
    _ ≤ N := hN

private theorem inverse_power_sum_bound_shevem_param_height_bounds_2 {l k : ℝ} (choice_H_plus_one_le_2_b : 10 ^ 6 ≤ l) (kappa_injective : 0 ≤ k) (hk : k ≤ 2 * l) :
    l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 ≤ 2 * l⁻¹ ^ 3 := by
  have p_adic_prime_nonzero : 0 < l := by linarith
  have x0 : 0 < l⁻¹ := inv_pos.2 p_adic_prime_nonzero
  have x1 : l⁻¹ ≤ 1 / 10 := by rw [inv_le_comm₀ p_adic_prime_nonzero (by norm_num)]; linarith
  have scalar_coefficient_map : k * l⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ p_adic_prime_nonzero]; linarith
  have h_nonneg_kl : 0 ≤ k * l⁻¹ := by positivity
  have hx2 : l⁻¹ ^ 2 ≤ 1 / 100 := by nlinarith
  have a1 : l⁻¹ ^ 5 ≤ l⁻¹ ^ 3 / 100 := by
    have := mul_le_mul_of_nonneg_left hx2 (pow_pos x0 3).le
    rw [show l⁻¹ ^ 5 = l⁻¹ ^ 3 * l⁻¹ ^ 2 by ring]
    linarith
  have a2 : l⁻¹ ^ 6 ≤ l⁻¹ ^ 5 := pow_le_pow_of_le_one x0.le (by linarith) (by norm_num)
  calc l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 = l⁻¹ ^ 5 + (k * l⁻¹) ^ 2 * l⁻¹ ^ 5 + (k * l⁻¹) * l⁻¹ ^ 6 := by ring
    _ ≤ l⁻¹ ^ 5 + 2 ^ 2 * l⁻¹ ^ 5 + 2 * l⁻¹ ^ 6 := by gcongr
    _ ≤ 2 * l⁻¹ ^ 3 := by linarith [pow_pos x0 3]

private theorem quadratic_bound_with_parameters_shevem_param_height_bounds {nu r Y expression_valuation_geometric_conditions_5 Ψ l t k : ℝ} (sequence_property_transfer_tower_growth_exponential_bounds : 0 ≤ nu) (height_zero_real : 0 ≤ r) (hr : r ≤ nu + 2)
    (hu : nu ≤ 3 / 2 * l * t) (hk : l ≤ k) (choice_H_plus_one_le_2_b : 10 ^ 6 ≤ l) (opaque_implication_3 : 4 ≤ t) (exp_nilpotent_intertiner : Ψ ≤ r ^ 2 - Y + 4 * r ^ 2 / k)
    (hY : expression_valuation_geometric_conditions_5 ≤ Y) : expression_valuation_geometric_conditions_5 ≤ nu ^ 2 - Ψ + 23 * l * t ^ 2 := by
  have p_adic_prime_nonzero : 0 < l := by linarith
  have r2 : r ≤ 2 * l * t := by nlinarith
  have h1 : 4 * r ^ 2 / k ≤ 4 * r ^ 2 / l := div_le_div_of_nonneg_left (by positivity) p_adic_prime_nonzero hk
  have h2 : 4 * r ^ 2 / l ≤ 16 * l * t ^ 2 := by
    rw [div_le_iff₀ p_adic_prime_nonzero]
    nlinarith [pow_le_pow_left₀ height_zero_real r2 2]
  have h3 : r ^ 2 ≤ nu ^ 2 + 4 * nu + 4 := by nlinarith
  have h4 : 4 * nu + 4 ≤ 7 * l * t ^ 2 := by nlinarith
  linarith

end inductive_step_insertion

theorem main_inductive_step_assembly (h_pair_bounds : pair_index_matrix_bounds) (h_base_point : base_point_existence_lattice_approximation_construction_3) (h_param_constraints_5 : parameter_constraints_lattice_approximation_construction)
    (h_extend_indep : extend_independent_family) : inductive_step_insertion := by
  intro _ A d C n a s _ _ _ 𝒮 T c I u uo R B ς e δ hA hs st hR hB hu hn i
  classical
  have ok := hs.ok
  obtain ⟨-, -, -, -, -, -, log_height_upper_bound_height_bounds_and_monotonicity, -⟩ := h_param_constraints_5 hs
  have implies_conjunction_of_properties : (10 : ℝ) ^ 6 ≤ trace_norm_weight s := (bounded_height_framework.schanuel_constants_2.bound_by_million le_rfl).trans ok.1
  have implies_hecke_eigenvec_and_sl2_triple_3 : 57 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.al := by
    have := hs.exponent
    have := hs.order
    have := hs.accuracy
    nlinarith
  have drop_prefix_x : trace_norm_weight s ^ 57 ≤ s.lam := ok.t_pow_a_le_lam implies_hecke_eigenvec_and_sl2_triple_3
  have h_ideal_le_bound : s.lam ^ 530 ≤ s.J := ok.lam_pow_a_le_J bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.h_be_lower_bound
  have expanded_bound_sq_le_log : Real.log s.J ≤ trace_norm_weight s := ok.2.2.2
  have hC : 198 * C ≤ trace_norm_weight s :=
    (bounded_height_framework.schanuel_constants_2.bound_by_million_times_m_plus_one (by linarith only [(inferInstance : bounded_height_framework.schanuel_constants_2.shift_le_out C).le, (bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.m).cast_nonneg (α := ℝ)])).trans ok.1
  have C0 : 0 ≤ C := hA.nonneg
  have t1 : (1 : ℝ) ≤ trace_norm_weight s := le_trans (by norm_num) implies_conjunction_of_properties
  have h_root_bound_2 : trace_norm_weight s ^ 6 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans drop_prefix_x
  have root_le_lam : trace_norm_weight s ≤ s.lam := (le_self_pow₀ t1 (by norm_num)).trans drop_prefix_x
  have h_root_sq_le_lam : trace_norm_weight s ^ 2 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans h_root_bound_2
  have t11 : 11 * trace_norm_weight s ≤ s.lam := by nlinarith only [h_root_sq_le_lam, implies_conjunction_of_properties, t1]
  have choice_H_plus_one_le_2_b : (10 : ℝ) ^ 6 ≤ s.lam := implies_conjunction_of_properties.trans root_le_lam
  have p_adic_prime_nonzero : 0 < s.lam := by linarith only [choice_H_plus_one_le_2_b]
  have l1 : (1 : ℝ) ≤ s.lam := by linarith only [choice_H_plus_one_le_2_b]
  have h_lam_sq_le : s.lam ^ 20 ≤ s.J := (pow_le_pow_right₀ l1 (by norm_num)).trans h_ideal_le_bound
  have galois_sum_bound : (1 : ℝ) ≤ s.J := (one_le_pow₀ l1).trans h_lam_sq_le
  have h_lam_le_j : s.lam ≤ s.J := (le_self_pow₀ l1 (by norm_num)).trans h_lam_sq_le
  have hJ2 : 2 * s.lam ≤ s.J := by
    have : 2 * s.lam ≤ s.lam ^ 20 := by
      calc 2 * s.lam ≤ s.lam * s.lam := by gcongr; linarith only [choice_H_plus_one_le_2_b]
        _ = s.lam ^ 2 := by ring
        _ ≤ s.lam ^ 20 := pow_le_pow_right₀ l1 (by norm_num)
    exact this.trans h_lam_sq_le
  have h_pow_le_6 : s.J ≤ s.J ^ 10 := le_self_pow₀ galois_sum_bound (by norm_num)
  have pair_relation_def : 0 ≤ R := matrix_reduction_relation.IsRat.is_rat_radius_nonneg_projection_norm_quasirandom_bounds_3 st.rat
  obtain ⟨w, finite_dual_of_finite, h_weight_bound_15, weight_exponent, h_unit_modulation, unit_modulation⟩ := st.rat.quantize_step hA one_pos (R' := R + 2) (by linarith only [])
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, R₀ = ⌊R + 2⌋₊ := ⟨_, rfl⟩
  have h_is_step_filtration : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations w R₀ := hR₀ ▸ inductive_step_insertion.height_bound_from_measure (by linarith only [pair_relation_def]) h_weight_bound_15
  have r0_le_r_plus_two : (R₀ : ℝ) ≤ R + 2 := hR₀ ▸ Nat.floor_le (by linarith only [pair_relation_def])
  set g := (c.box i).g
  have scaled_ker_projection : ∀ t, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g t • w) R₀ := fun t =>
    bounded_at_one_iff.1 ((smul_preserves_truncation_and (g t) (δ := 1)).2 (bounded_at_one_iff.2 h_is_step_filtration))
  set k := ⌈s.lam⌉₊ with hk
  set m' := ⌈8 * s.J ^ 10 / k⌉₊ with hm'
  have exists_compatible_beta : s.lam ≤ k := Nat.le_ceil _
  have hku : (k : ℝ) ≤ 2 * s.lam := (Nat.ceil_lt_add_one p_adic_prime_nonzero.le).le.trans (by linarith only [l1])
  have kappa_injective : 0 < k := by exact_mod_cast p_adic_prime_nonzero.trans_le exists_compatible_beta
  have final_assembly_result : 8 * s.J ^ 10 ≤ (k : ℝ) * m' := by
    have := Nat.le_ceil (8 * s.J ^ 10 / k)
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  have h_k_mul_bound : (k : ℝ) * m' ≤ 9 * s.J ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 8 * s.J ^ 10 / k by positivity)
    rw [← hm'] at this
    have h1 : (k : ℝ) * m' ≤ k * (8 * s.J ^ 10 / k + 1) := by gcongr
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one] at h1
    have : (k : ℝ) ≤ s.J ^ 10 := hku.trans (hJ2.trans h_pow_le_6)
    linarith only [h1, this]
  have m0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h] at final_assembly_result
      push_cast at final_assembly_result
      linarith only [final_assembly_result, pow_pos (by linarith only [galois_sum_bound] : (0 : ℝ) < s.J) 10]
    · exact h
  obtain ⟨v, E, boolean_component_weight, h_eval_factorization, he_apply, h_taylor_eq, exp_nilpotent_intertiner⟩ := h_pair_bounds (K := ℚ) (M := A.M) (k := k) (m' := m') (R := R₀)
    (fun t => g t • w) (r := p_adic_norm_formula w) kappa_injective m0 scaled_ker_projection (fun t => inductive_step_insertion.scalar_mul_preserves_height _ _)
  have comp_injective_on_functions : Function.Injective v := fun a b h => by
    by_contra hab
    exact E.reduced_matrix_construction hab (by simp [h_eval_factorization, matrix_map_int_to_ring, h])
  have h_km_ne_zero : 1 ≤ k * m' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero kappa_injective.ne' m0.ne')
  set Z := inductive_step_insertion.injective_construction E v (k * m') h_eval_factorization (fun a => by rw [he_apply]; exact finite_dual_of_finite.map_submodule_by_linear _) (fun a => (boolean_component_weight a).2) h_km_ne_zero with z_def_3
  have eval_linear_fiber_at_infinity : Z.bounded_prime_predicate (imag_det_def (0, 1)) := ⟨by simp [imag_det_def], fun a => by
    have := (boolean_component_weight a).1
    simp [Z, inductive_step_insertion.injective_construction, matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, h_eval_factorization, matrix_map_int_to_ring, imag_det_def]
    omega⟩
  have h_lower_bound_20 : 2 ≤ s.lam * trace_norm_weight s ^ 2 :=
    le_trans (by linarith only [choice_H_plus_one_le_2_b]) (le_mul_of_one_le_right p_adic_prime_nonzero.le (one_le_pow₀ t1))
  have valuation_compat_expansion : (R₀ : ℝ) ≤ 3 * s.lam * trace_norm_weight s ^ 2 := by linarith only [r0_le_r_plus_two, hR, h_lower_bound_20]
  have hH : (Z.H : ℝ) ≤ 9 * s.J ^ 10 := by
    show (((k * m' : ℕ)) : ℝ) ≤ _
    push_cast
    exact h_k_mul_bound
  have hX := inductive_step_insertion.product_bound_by_power_shevem_param_height_bounds t1 h_root_bound_2 choice_H_plus_one_le_2_b h_lam_sq_le hH (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) valuation_compat_expansion
  have h_le_bound := inductive_step_insertion.log_bound_from_power (by positivity) hX galois_sum_bound expanded_bound_sq_le_log
  have hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * Z.H * (k * R₀)) ≤ k * s.lam ^ 4 :=
    inductive_step_insertion.polynomial_inequality_main C0 hC t1 h_root_bound_2 (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) valuation_compat_expansion h_le_bound
  have h_total_rank_eq : (Z.is_real_vector : ℝ) = k * R₀ := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, Z, inductive_step_insertion.injective_construction, h_taylor_eq]
  obtain ⟨rational_inner_product_under_cubic_eigenvalue, mean'⟩ := inductive_step_insertion.rat_approximation_from_shevem hA kappa_injective Z eval_linear_fiber_at_infinity (fun a => h_taylor_eq a) (B := B) (L := s.lam ^ 4) (μ := w.step_mean)
    (fun a => by show d.D (E.z a) ≤ B; rw [he_apply]; exact (d.degree_invariant_under_torsor _ finite_dual_of_finite).trans_le weight_exponent)
    (fun a => by show (E.z a).step_mean = w.step_mean; rw [he_apply]; exact (group_action_preserves_components _ _).2) (by linarith only [unit_modulation]) hL

  set y := (k : ℝ≥0)⁻¹ • Z.box_sum_over_finite_set (imag_det_def (0, 1)) with hy
  have h_matrix_eq : (Z.is_real_vector : ℝ) ≤ s.lam ^ 5 := by
    rw [h_total_rank_eq]
    calc (k : ℝ) * R₀ ≤ (2 * s.lam) * (3 * s.lam * trace_norm_weight s ^ 2) :=
          mul_le_mul hku valuation_compat_expansion (Nat.cast_nonneg _) (by positivity)
      _ = 6 * s.lam ^ 2 * trace_norm_weight s ^ 2 := by ring
      _ ≤ s.lam * s.lam ^ 2 * s.lam := by
          gcongr
          linarith only [choice_H_plus_one_le_2_b]
      _ = s.lam ^ 4 := by ring
      _ ≤ s.lam ^ 5 := pow_le_pow_right₀ l1 (by norm_num)
  have log_bound_10 : Real.log (2 * Z.H * Z.is_real_vector) ≤ s.lam ^ 5 := by
    rw [h_total_rank_eq]
    exact h_le_bound.trans (t11.trans (le_self_pow₀ l1 (by norm_num)))
  have h_sum_eq_9 : ∑ a, d.D (Z.z a) ≤ s.J ^ 4 := by
    have hle : ∀ a, d.D (Z.z a) ≤ B := fun a => by
      show d.D (E.z a) ≤ B; rw [he_apply]; exact (d.degree_invariant_under_torsor _ finite_dual_of_finite).trans_le weight_exponent
    have := Finset.sum_le_card_nsmul Finset.univ (fun a => d.D (Z.z a)) B fun a _ => hle a
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc ∑ a, d.D (Z.z a) ≤ k * B := this
      _ ≤ (2 * s.lam) * s.J := by
          rcases le_total 0 B with hB0 | hB0
          · exact mul_le_mul hku hB hB0 (by positivity)
          · have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hB0
            have h2 : 0 ≤ 2 * s.lam * s.J := by positivity
            linarith only [h1, h2]
      _ ≤ s.J * s.J := by gcongr
      _ = s.J ^ 2 := by ring
      _ ≤ s.J ^ 4 := pow_le_pow_right₀ galois_sum_bound (by norm_num)
  have last_component_5 := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 (bounded_height_framework.schanuel_constants_2.elliptic_curve_point_approximation_probabilistic_independence_bounds_5 (C₀ := 10) hA le_rfl 5
    (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))) s ok Z h_matrix_eq log_bound_10 h_sum_eq_9
  have h_remaining_assumption := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 (bounded_height_framework.schanuel_constants_2.eventually_J9_le (C₀ := 10) le_rfl) s ok
  have h_vec_mul_zero : ∀ a, (v a : ℝ) ≤ s.J ^ 11 := fun a => by
    have : (v a : ℝ) ≤ k * m' := by exact_mod_cast (boolean_component_weight a).2
    calc (v a : ℝ) ≤ 9 * s.J ^ 10 := this.trans h_k_mul_bound
      _ ≤ s.J * s.J ^ 10 := by gcongr; linarith only [hJ2, choice_H_plus_one_le_2_b]
      _ = s.J ^ 11 := by ring
  have log_j_bound : 2 * Real.log (s.J ^ 11) ≤ s.sc_inv_lam_pow_c 7 * prime_count_in_interval 10 s.J :=
    inductive_step_insertion.log_J_bound_by_inverse_power_N root_le_lam choice_H_plus_one_le_2_b h_lam_sq_le expanded_bound_sq_le_log h_remaining_assumption
  have prime_avoid_divisibility := inductive_step_insertion.exists_prime_avoiding_divisibility (C₀ := 10) (J := s.J) comp_injective_on_functions (fun a => (boolean_component_weight a).1) h_vec_mul_zero log_j_bound
    (by unfold Sc.sc_inv_lam_pow_c; exact pow_nonneg (inv_nonneg.2 p_adic_prime_nonzero.le) _)
  have good := (st.good.tower_le_prod last_component_5).tower_le_prod prime_avoid_divisibility
  have hε : ς + s.sc_inv_lam_pow_c 5 + (k * k + k) * s.sc_inv_lam_pow_c 7 ≤ ς + 2 * s.sc_inv_lam_pow_c 3 := by
    have := inductive_step_insertion.inverse_power_sum_bound_shevem_param_height_bounds_2 choice_H_plus_one_le_2_b (Nat.cast_nonneg k) hku
    unfold Sc.sc_inv_lam_pow_c
    linarith only [this]
  set Q : product_dimension_structure 10 s.J → Prop := fun p => ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧
    ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) ∧ weighted_homogeneous_support_condition (T.low p) c I δ (uo p) with hQ
  set h_witness_11 : ∀ p, (𝒮 p).W.M.F := fun p => if Q p then
    (k : ℝ≥0)⁻¹ • one_point_weighted_sum_probabilistic_independence_bounds (p.1 : ℕ) (fun a => (v a : ℤ)) (fun a => g (v a) • uo p) 0 else 0 with scaled_eval_sum

  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ, Ψ = 𝔼 t : Fin (k * m'),
      dist (g ((t : ℕ) + 1) • w) ((k : ℝ≥0)⁻¹ • E.prime_power_vanishing.box_sum_over_finite_set ((((t : ℕ) + 1 : ℕ) : ℚ), 1)) ^ 2 := ⟨_, rfl⟩
  have h_psi_bound : Ψ ≤ p_adic_norm_formula w ^ 2 - p_adic_norm_formula ((k : ℝ≥0)⁻¹ • E.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 + 4 * p_adic_norm_formula w ^ 2 / k := by
    rw [hΨ]; exact exp_nilpotent_intertiner
  have hm1 : k * m' = (k * m' - 1) + 1 := by omega
  have inv_lam_pow_le : s.sc_inv_lam_pow_c 5 ≤ 1 / 2 := by
    unfold Sc.sc_inv_lam_pow_c
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith only [le_self_pow₀ l1 (show 5 ≠ 0 by norm_num), choice_H_plus_one_le_2_b]
  have sc_inv_lam_pow_nonneg : 0 ≤ s.sc_inv_lam_pow_c 5 := by unfold Sc.sc_inv_lam_pow_c; exact pow_nonneg (inv_nonneg.2 p_adic_prime_nonzero.le) _
  have inverse_det_in_subring : ((k : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
    push_cast
    exact inv_le_one_of_one_le₀ (by exact_mod_cast kappa_injective)
  have matrix_right_inverse : (1 : ℝ) ≤ k := by exact_mod_cast kappa_injective
  have step_construction : ∀ p : product_dimension_structure 10 s.J, ((dist (A.field_map p.1 u) ((𝒮 p).core_morphism_map (uo p)) ≤ e ∧ weighted_homogeneous_support_condition (T.low p) c I δ (uo p)) ∧
      (∀ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.res p.1).M k, Z.matrix_family_local_compat p.1 E' → ∀ x : ℤ × ℤ, E'.bounded_prime_predicate (x.1, x.2) →
        dist (A.field_map p.1 (Z.box_sum_over_finite_set (imag_det_def x))) (E'.box_sum_over_finite_set (x.1, x.2)) ≤ s.sc_inv_lam_pow_c 5)) ∧
      ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) →
      Q p ∧ dist (A.field_map p.1 y.is_rat_of) ((𝒮 p).core_morphism_map (h_witness_11 p)) ≤ e + 5 ∧
        dist (g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5 := by
    rintro p ⟨⟨⟨hd, hab⟩, hf⟩, hnd⟩
    have hq : Q p := ⟨hnd, hab⟩
    set P := p.1 with hP
    have hc : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod P)) :=
      inductive_step_insertion.char_p_injective_from_nondiv (P : ℕ) hnd.1
    have h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod P)) ≠ 0 := fun a h =>
      hnd.2 a ((CharP.intCast_eq_zero_iff _ (P : ℕ) _).1 h)
    set E' := inductive_step_insertion.onepoint_image_finset_probabilistic_independence_bounds (M := (A.res P).M) v hc (fun a => A.field_map P (E.z a)) E.R
      (fun a => matroid_structure_entropy_decomposition_determinant_3.preserved_under_submodule_elimination_and_entropy_4 _ (E.int a)) with h_k_exists_3
    have h_main_bound_2 : Z.matrix_family_local_compat P E' := ⟨fun _ => rfl, fun _ => rfl, rfl⟩
    have unit_of_not_dvd : dist (A.field_map P w) ((𝒮 p).core_morphism_map (uo p)) ≤ 2 + e :=
      (dist_triangle _ (A.field_map P u) _).trans (add_le_add ((map_is_lipschitz_one_lattice_configuration_box_element P w u).trans (by linarith only [h_unit_modulation])) hd)
    have e0 : 0 ≤ e := dist_nonneg.trans hd
    refine ⟨hq, ?_, ?_⟩
    · have e1 : dist (A.field_map P y.is_rat_of) (A.field_map P y) ≤ 2 := by
        refine (map_is_lipschitz_one_lattice_configuration_box_element P _ _).trans ?_
        rw [show y.is_rat_of = y.translate_step (-y.step_mean) from rfl, step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_3 (submodule_index_one A), abs_neg, mean']
        linarith only [unit_modulation]
      have h_twisted_steps : E'.bounded_prime_predicate (((0 : ℤ) : AlgebraicClosure (ZMod P)), ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
        inductive_step_insertion.shevem_param_nonvanishing _ _ _ _ _ fun a => by simpa using h0 a
      have f1 := hf E' h_main_bound_2 (0, 1) h_twisted_steps
      have f2 := inductive_step_insertion.dist_bound_shevem_eval (𝒮 p) hc (fun a => A.field_map P (E.z a)) E.R
        (fun a => matroid_structure_entropy_decomposition_determinant_3.preserved_under_submodule_elimination_and_entropy_4 _ (E.int a)) h0 (fun a => g (v a) • uo p)
      have l_fixes_vector_c : ∑ a, dist (A.field_map P (E.z a)) ((𝒮 p).core_morphism_map (g (v a) • uo p)) ≤ k * (2 + e) := by
        have := Finset.sum_le_card_nsmul Finset.univ
          (fun a => dist (A.field_map P (E.z a)) ((𝒮 p).core_morphism_map (g (v a) • uo p))) (2 + e) fun a _ => by
          rw [he_apply, projection_commutes_with_smul_probabilistic_independence_bounds_3, dense_embedding_data.group_smul_x, _root_.dist_smul]
          exact unit_of_not_dvd
        rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have e2 : dist (A.field_map P y) ((𝒮 p).core_morphism_map (h_witness_11 p)) ≤ s.sc_inv_lam_pow_c 5 + (2 + e) := by
        simp only [scaled_eval_sum, hq, ↓reduceIte]
        rw [dense_embedding_data.nnonneg_smul, hy, matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.dist_smul_nnreal]
        have := (dist_triangle _ _ _).trans (add_le_add f1 (f2.trans l_fixes_vector_c))
        rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith only [matrix_right_inverse])]
        linarith only [this, mul_nonneg (sub_nonneg.2 matrix_right_inverse) sc_inv_lam_pow_nonneg]
      linarith only [dist_triangle (A.field_map P y.is_rat_of) (A.field_map P y) ((𝒮 p).core_morphism_map (h_witness_11 p)), e1, e2, inv_lam_pow_le]
    · have z_sub_x_ne_zero : 8 * k ≤ (P : ℕ) := by
        have : (8 * k : ℝ) ≤ (P : ℕ) := by
          calc (8 * k : ℝ) ≤ 8 * s.J := by linarith only [hku, hJ2]
            _ ≤ s.J * s.J := by gcongr; linarith only [hJ2, choice_H_plus_one_le_2_b]
            _ = s.J ^ 2 := by ring
            _ ≤ s.J ^ 10 := pow_le_pow_right₀ galois_sum_bound (by norm_num)
            _ ≤ _ := p.2.1
        exact_mod_cast this
      have h4 : 4 * (P : ℕ) ≤ (k * m' - 1) + 1 := by
        rw [← hm1]
        have : (4 * (P : ℕ) : ℝ) ≤ k * m' := by linarith only [p.2.2, final_assembly_result]
        exact_mod_cast this
      have hξ : ∀ x : ℕ, (∀ a, (x : algebraic_closure_zmod P) ≠ ((v a : ℕ) : algebraic_closure_zmod P)) →
          dist (A.field_map P ((k : ℝ≥0)⁻¹ • E.prime_power_vanishing.box_sum_over_finite_set ((x : ℚ), 1))) ((k : ℝ≥0)⁻¹ • E'.prime_power_vanishing.box_sum_over_finite_set ((x : algebraic_closure_zmod P), 1)) ≤
            s.sc_inv_lam_pow_c 5 := fun x hx => by
        have h_twisted_complement : E.bounded_prime_predicate ((x : ℚ), 1) := ⟨by simp, fun a h => hx a (by
          rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, h_eval_factorization] at h
          simp [matrix_map_int_to_ring] at h
          have : x = v a := by exact_mod_cast (sub_eq_zero.1 (by linarith only [h] : (x : ℚ) - v a = 0))
          rw [this])⟩
        have h_bad_ring_empty : E'.bounded_prime_predicate ((((x : ℤ)) : AlgebraicClosure (ZMod P)), ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
          inductive_step_insertion.shevem_param_nonvanishing _ _ _ _ _ fun a h => hx a (by
            push_cast at h
            exact sub_eq_zero.1 h)
        have f := hf E' h_main_bound_2 ((x : ℤ), 1) h_bad_ring_empty
        have h_copied_2 := h_bad_ring_empty
        rw [Int.cast_natCast, Int.cast_one] at h_copied_2
        simp only [imag_det_def, Int.cast_natCast, Int.cast_one] at f
        rw [E.step_id_on_valid h_twisted_complement, E'.step_id_on_valid h_copied_2, matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.dist_smul_nnreal]
        exact (mul_le_of_le_one_left dist_nonneg inverse_det_in_subring).trans f
      have mv := matrix_reduction_relation.prime_dist_bound P (m := k * m' - 1) z_sub_x_ne_zero h4 (g := g) (c.box i).g_add w
        (fun x : ℚ => (k : ℝ≥0)⁻¹ • E.prime_power_vanishing.box_sum_over_finite_set (x, 1)) (fun x => (k : ℝ≥0)⁻¹ • E'.prime_power_vanishing.box_sum_over_finite_set (x, 1))
        (fun a => ((v a : ℕ) : algebraic_closure_zmod P)) hξ
      have approximation_bound_3 := inductive_step_insertion.expectation_congr_fin hm1.symm
        (fun t : ℕ => dist (g (t + 1) • w) ((k : ℝ≥0)⁻¹ • E.prime_power_vanishing.box_sum_over_finite_set (((t + 1 : ℕ) : ℚ), 1)) ^ 2)
      have h_exists_32 : dist (g P • A.field_map P w) (A.field_map P w) ≤ 3 * √Ψ + 2 * s.sc_inv_lam_pow_c 5 := by
        rw [hΨ, ← approximation_bound_3]
        exact mv
      rw [← dense_embedding_data.embedding_is_isometry (𝒮 p), dense_embedding_data.group_smul_x]
      have t1 : dist (g P • (𝒮 p).core_morphism_map (uo p)) (g P • A.field_map P w) ≤ 2 + e := by
        rw [_root_.dist_smul, dist_comm]
        exact unit_of_not_dvd
      linarith only [dist_triangle4 (g P • (𝒮 p).core_morphism_map (uo p)) (g P • A.field_map P w) (A.field_map P w) ((𝒮 p).core_morphism_map (uo p)),
        dist_comm (A.field_map P w) ((𝒮 p).core_morphism_map (uo p)), t1, h_exists_32, unit_of_not_dvd, inv_lam_pow_le]
  set I' := insert (c.name n) I with hI'
  have sub : I ⊆ I' := Finset.subset_insert _ _
  have : ∀ j, NeZero (size n s j) := fun j => ⟨by simp [size, Sc.weight_function_sieve_bilinear_intersection_axioms]⟩
  have size_pow_bound : ∀ j < n, ((size n s (j + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ (size n s j : ℕ) := fun j hj => by
    have e : 3 * n + 51 - j = (3 * n + 51 - (j + 1)) + 1 := by omega
    simp only [size]
    rw [e]
    have := log_height_upper_bound_height_bounds_and_monotonicity (3 * n + 51 - (j + 1))
    have : (0 : ℝ) ≤ (s.weight_function_sieve_bilinear_intersection_axioms n 10 (3 * n + 51 - (j + 1)) : ℝ) * s.J ^ 45 := by positivity
    linarith
  have norm_inv_two_rat_le_one : ∀ j, 2 ≤ size n s j := fun j => by simp [size, Sc.weight_function_sieve_bilinear_intersection_axioms]
  have hmem : ∀ j ≤ n, c.name j ∈ I' := fun j hj => by
    rcases hj.lt_or_eq with hj | rfl
    · exact Finset.mem_insert_of_mem (st.mem j hj)
    · exact Finset.mem_insert_self _ _
  have h3 : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ k by linarith only [exists_compatible_beta, choice_H_plus_one_le_2_b])
  have hlk : (s.lam_eq : ℝ) ≤ k := by rw [Sc.lam_eq, Real.coe_toNNReal _ p_adic_prime_nonzero.le]; exact exists_compatible_beta
  have h_v_bound : ∀ a, (v a : ℝ) ≤ s.J ^ 40 := fun a => (h_vec_mul_zero a).trans (pow_le_pow_right₀ galois_sum_bound (by norm_num))
  have prod_in_weight_submodule : ∀ p, Q p → stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I') (h_witness_11 p) ∧ weighted_homogeneous_support_condition (T.low p) c I' (δ + 2) (h_witness_11 p) := fun p hq => by
    simp only [scaled_eval_sum, hq, ↓reduceIte]
    have num := h_base_point hs p
    have hinj : Function.Injective fun a => ((v a : ℕ) : ZMod (p.1 : ℕ)) := fun a b h =>
      inductive_step_insertion.char_p_injective_from_nondiv (K := ZMod (p.1 : ℕ)) (p.1 : ℕ) hq.1.1 (by simpa using h)
    exact h_extend_indep (T.low p) c i v num.1 num.2.1 size_pow_bound norm_inv_two_rat_le_one le_rfl hmem
      ((st.fix p).mono (coordinate_projection_support.depends_on_implies_membership sub))
      (fun E hE hind => hq.2 E hE (hind.mono (fun _ _ h => h) (coordinate_projection_support.depends_on_implies_membership sub))) h3 hlk h_v_bound hinj
  have hnorm : p_adic_norm_formula y.is_rat_of ^ 2 ≤ p_adic_norm_formula u ^ 2 - Ψ + 23 * s.lam * trace_norm_weight s ^ 2 := by
    have hy0 : p_adic_norm_formula y.is_rat_of ^ 2 ≤ p_adic_norm_formula y ^ 2 := by
      rw [step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp (submodule_index_one A)]
      linarith only [sq_nonneg y.step_mean]
    have h_int_rat_pair : imag_det_def (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [imag_det_def]
    have h_y_witness : y = (k : ℝ≥0)⁻¹ • E.prime_power_vanishing.box_sum_over_finite_set (0, 1) := by
      rw [hy, h_int_rat_pair, E.step_id_on_valid (h_int_rat_pair ▸ eval_linear_fiber_at_infinity)]
      rfl
    have hr : p_adic_norm_formula w ≤ p_adic_norm_formula u + 2 := by
      unfold p_adic_norm_formula
      linarith only [dist_triangle w u 0, h_unit_modulation]
    rw [← h_y_witness] at h_psi_bound
    exact inductive_step_insertion.quadratic_bound_with_parameters_shevem_param_height_bounds (norm_nonneg_normed_cone_structure_3 u) (norm_nonneg_normed_cone_structure_3 w) hr hu exists_compatible_beta choice_H_plus_one_le_2_b (by linarith only [implies_conjunction_of_properties]) h_psi_bound hy0
  refine ⟨Ψ, y.is_rat_of, h_witness_11, ⟨rational_inner_product_under_cubic_eigenvalue.mono (by linarith only [r0_le_r_plus_two]) le_rfl, fun j hj => Finset.mem_insert_of_mem (st.mem j hj),
    fun p => ?_, good.mono hε fun p hp => ⟨(step_construction p hp).2.1, (prod_in_weight_submodule p (step_construction p hp).1).2⟩⟩, hnorm,
    good.mono hε fun p hp => (step_construction p hp).2.2⟩
  by_cases hq : Q p
  · exact (prod_in_weight_submodule p hq).1
  · simp only [scaled_eval_sum, hq, ↓reduceIte]
    exact fun h _ => smul_zero_eq_zero_indexed_family_kernel_3 h

end bounded_height_framework.E.lattice_approximation_construction
