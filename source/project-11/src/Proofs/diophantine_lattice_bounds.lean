import Proofs.lattice_approximation_existence
import Proofs.distance_approx_bound_transfer
import Proofs.lattice_approximation_closure
import Proofs.sieve_evaluation_bounds

open scoped NNReal BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous.lattice_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

def diophantine_approximation_main_lattice_approximation : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → integer_field_index) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    structure_main_hypotheses_multivariate_polynomial_homogeneous S b J t → growth_conditions n b C S.degree_bound_formula_smooth_frame_approximation_height_bounds J t → (∀ α, z α ∈ S.sizes ∧ locally_approximable_within_error (Z
        α) (z α) π) →
        π ≤ J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ⌊t ^ (b + 16)⌋₊ ∧ S.is_meet_generated y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α,
          top_val n S.κ (fun j => a (α, j)) * z α + (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      divisibility_pair S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)

private lemma inverse_power_bounds_for_large_J {J : ℝ} (left_kernel_of_one_minus_eps : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have j_squared_eq_neg_one : 0 < J := by linarith
  set s := J ^ (-1 / 6 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg j_squared_eq_neg_one.le _
  have house_pow_le_pow_house (k : ℕ) : s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul j_squared_eq_neg_one.le]
  have reduction_coordinate_height_dichotomy : s ^ 6 = J⁻¹ := by rw [house_pow_le_pow_house]; norm_num [Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by rw [house_pow_le_pow_house]; norm_num
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by rw [house_pow_le_pow_house]; norm_num
  have half_r_s_eq : s ≤ 1 / 2 := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by norm_num) ?_
    rw [reduction_coordinate_height_dichotomy]
    calc J⁻¹ ≤ 64⁻¹ := inv_anti₀ (by norm_num) left_kernel_of_one_minus_eps
      _ = (1 / 2) ^ 6 := by norm_num
  rw [← h2, ← h3, ← reduction_coordinate_height_dichotomy]
  have blocks_eq : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans half_r_s_eq
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left blocks_eq (pow_nonneg hs0 2),
      mul_le_mul_of_nonneg_left half_r_s_eq (pow_nonneg hs0 2)]
  · nlinarith [mul_le_mul_of_nonneg_left half_r_s_eq hs0]

private lemma sum_reindex_with_linear_weight {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, top_val n κ (fun j => a (α, j)) * z α =
      ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [measure_minkowski_constructions.top_val, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma expand_structured_sum_decomposition {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ :
    Type}
    [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    weighted_sum_with_bound S z a =
      (1 + S.witness_reciprocal_log) * ∑ α, top_val n S.κ
          (fun j => a (α, j)) * z α + S.expr_a_scale_weighted_power_sum * ∑ x, (a x : ℝ) +
        Fintype.card (σ × Fin n) * (2 * S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^ 2) := by
  simp only [weighted_sum_with_bound, measure_minkowski_constructions.top_val, Finset.mul_sum, Finset.sum_mul,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma ceiling_product_bound_t_b_plus_16 {t : ℝ} {K ρ b : ℕ} (ht : 20 ≤ t) (hK : (K : ℝ) ≤ t ^ 7)
    (hρ : (ρ : ℝ) ≤ t ^ (b + 5)) : ((K * (⌈t ^ 3 * ρ⌉₊ + 1) : ℕ) : ℝ) ≤ t ^ (b + 16) := by
  have height_of_finite_family_nonneg : 0 ≤ t := by linarith
  have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ t ^ 3 * (ρ : ℝ))
  have h2 : t ^ 3 * (ρ : ℝ) ≤ t ^ (b + 8) :=
    (mul_le_mul_of_nonneg_left hρ (by positivity)).trans_eq (by ring)
  have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ (by linarith) (by omega)
  push_cast
  calc (K : ℝ) * (⌈t ^ 3 * ρ⌉₊ + 1) ≤ t ^ 7 * (t ^ (b + 8) + 2) :=
        mul_le_mul hK (by linarith) (by positivity) (by positivity)
    _ = t ^ (b + 15) + 2 * t ^ 7 := by ring
    _ ≤ t ^ (b + 16) := by
        nlinarith [show t ^ (b + 16) = t * t ^ (b + 15) by ring, pow_nonneg height_of_finite_family_nonneg (b + 15)]

private lemma power_le_fourth_root_of_J {t J : ℝ} {b : ℕ} (ht : 1 ≤ t) (left_kernel_of_one_minus_eps : t ^ (10 * (b + 30)) ≤ J) :
    t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ ht (by omega)).trans left_kernel_of_one_minus_eps
  calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
    _ = J ^ (1 / 4 : ℝ) := by norm_num

private lemma square_le_J_from_fourth_root {R : ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (hR : 1 ≤ R)
    (h : (R : ℝ) ≤ J ^ (1 / 4 : ℝ)) : (R : ℝ) ^ 2 ≤ J := by
  have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  calc (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := by gcongr
    _ = J := by rw [← Real.rpow_natCast, ← Real.rpow_mul left_kernel_of_one_minus_eps]; norm_num

private lemma linear_combination_bound_by_L2J_over_t13 {t L J false_paired_element_from_galois s K c R : ℝ} (ht : 20 ≤ t) (hL : t ^ 20 ≤ L) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (h_a_le_l : false_paired_element_from_galois ≤ L ^ 2 * J / t ^ 17) (hs0 : 0 ≤ s) (hs : s ≤ t ^ 3) (hK0 : 0 ≤ K)
    (hK : K ≤ t ^ 7) (hc : c ≤ t ^ 2) (hR : R ^ 2 ≤ J) :
    false_paired_element_from_galois * s + K * (2 * c * R ^ 2) ≤ L ^ 2 * J / t ^ 13 := by
  have height_of_finite_family_nonneg : 0 < t := by linarith
  set X := L ^ 2 / t ^ 14 with hX
  have x_le_g_pow : t ^ 26 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL 2
  have h1 : false_paired_element_from_galois * s ≤ X * J :=
    calc false_paired_element_from_galois * s ≤ L ^ 2 * J / t ^ 17 * t ^ 3 := mul_le_mul h_a_le_l hs hs0 (by positivity)
      _ = X * J := by rw [hX]; field_simp
  have hcR : c * R ^ 2 ≤ t ^ 2 * J :=
    (mul_le_mul_of_nonneg_right hc (sq_nonneg R)).trans
      (mul_le_mul_of_nonneg_left hR (sq_nonneg t))
  have h2 : K * (2 * c * R ^ 2) ≤ 2 * t ^ 9 * J :=
    calc K * (2 * c * R ^ 2) ≤ K * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left (by linarith) hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have h_sub_ne_zero : 2 * t ^ 9 ≤ X * (t - 1) := by
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) (by norm_num : 9 ≤ 26),
      pow_nonneg height_of_finite_family_nonneg.le 9]
  have e : L ^ 2 * J / t ^ 13 = X * J + X * (t - 1) * J := by rw [hX]; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right h_sub_ne_zero left_kernel_of_one_minus_eps]

private lemma weighted_sum_bound_by_J_cubed_over_2 {t L J M h : ℝ} {b : ℕ} (ht : 20 ≤ t) (height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h) (hh : h ≤ 1)
    (hM : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) (l_pos : 0 ≤ L) (hL : L ≤ 2 * t ^ b)
    (left_kernel_of_one_minus_eps : (t ^ b) ^ 2 * t ^ 7 ≤ J) (h_j_ge_400 : 400 ≤ J) :
    (1 + h) * M + L ^ 2 * J / t ^ 13 ≤ J ^ 3 / 2 := by
  have height_eq_one_when_in_ring : 1 ≤ t := by linarith
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have h1 : (1 + h) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
    (mul_le_mul_of_nonneg_left hM (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ height_eq_one_when_in_ring)
  have hL2 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by nlinarith
  have max_coefficient_norm : 8000 ≤ t ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 3]
  have galois_descent_main_group_action_analytic_chart_data : 1 ≤ t ^ 4 := one_le_pow₀ height_eq_one_when_in_ring
  have hB : 0 ≤ (t ^ b) ^ 2 := sq_nonneg _
  have h3 : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (t ^ b) ^ 2 * t ^ 7 := by
    rw [show t ^ 7 = t ^ 4 * t ^ 3 by ring]
    nlinarith [mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ 8 / 5 * t ^ 4 + 1),
      mul_le_mul_of_nonneg_left galois_descent_main_group_action_analytic_chart_data hB,
      mul_le_mul_of_nonneg_left max_coefficient_norm (mul_nonneg hB (by positivity : (0 : ℝ) ≤ t ^ 4))]
  have h4 := mul_le_mul_of_nonneg_right (h3.trans left_kernel_of_one_minus_eps) j_squared_eq_neg_one
  have e : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J =
      (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
  nlinarith [mul_self_nonneg J]

private lemma inverse_fifth_root_bound {t L s K e f tr : ℝ} (ht : 20 ≤ t) (hL : t ^ 12 ≤ L) (hs : 0 ≤ s)
    (hK0 : 0 ≤ K) (hK : K ≤ t ^ 7) (he : e ≤ L * (4 / t ^ 3 + 1 / t ^ 5)) (hf : f ≤ L / t ^ 6)
    (pred_trace : tr ≤ 3) : s * (e + f) + K * (2 + tr) ≤ L * (4 * (s / t ^ 3) + (1 + s) / t ^ 4) := by
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have l_pos : 0 ≤ L := (by positivity : (0 : ℝ) ≤ t ^ 12).trans hL
  have hu0 : 0 ≤ 1 / t := by positivity
  have hu : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) ht
  have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
    simp only [← one_div_pow]
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 1 / t + (1 / t) ^ 2 ≤ 1)
      (pow_nonneg hu0 4)]
  have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show t ^ 12 = t * t ^ 11 by ring, pow_nonneg height_of_finite_family_nonneg.le 11]
  have h_analytic_at_3 : K * (2 + tr) ≤ 5 * t ^ 7 := by nlinarith
  calc s * (e + f) + K * (2 + tr) ≤ s * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add he hf) hs) h_analytic_at_3
    _ = 4 * (s / t ^ 3) * L + s * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
    _ ≤ 4 * (s / t ^ 3) * L + s * L * (1 / t ^ 4) + L / t ^ 4 :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg hs l_pos))) h2
    _ = L * (4 * (s / t ^ 3) + (1 + s) / t ^ 4) := by ring

theorem diophantine_approximation_main_instance : diophantine_approximation_main_lattice_approximation := by
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, pred_trace, third_component_2⟩ := sieve_property_proof_trivial S b C J t hN hB
  have alternative_bound_from_bundle_holds : (n : ℝ) + 1 ≤ t := by linarith [hB.growth_bound.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have t_lower_bound_2 : 20 ≤ t := by linarith [hB.growth_bound.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have height_eq_one_when_in_ring : 1 ≤ t := by linarith
  have h_uniformizer_mem {k l : ℕ} (h : k ≤ l) : t ^ k ≤ t ^ l := pow_le_pow_right₀ height_eq_one_when_in_ring h
  have h_pow_le_j : t ^ (10 * (b + 30)) ≤ J := hB.h_growth_bound_4
  have hb20 : 20 ≤ b := hB.b_lower_bound
  have h_j_ge_400 : 400 ≤ J := by nlinarith [(h_uniformizer_mem (by omega : 2 ≤ 10 * (b + 30))).trans h_pow_le_j]
  have j_squared_eq_neg_one : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  set L : ℝ := (S.lam : ℝ) with hessian_def
  have complexification_tensor_lift : t ^ b ≤ L := by rw [hessian_def, hN.lam]; exact Nat.le_ceil _
  have hL2 : L ≤ t ^ b + 1 := by
    rw [hessian_def, hN.lam]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hr (x) : ⌈(a x : ℝ) * S.witness_exponent_floor⌉₊ + 1 ≤ ⌈t ^ 3 * (S.witness_exponent_floor : ℝ)⌉₊ + 1 := by
    have hax : (a x : ℝ) ≤ t ^ 3 :=
      (Finset.single_le_sum (fun y _ => (a y).2) (Finset.mem_univ x)).trans ha
    gcongr
  have hKr := ceiling_product_bound_t_b_plus_16 t_lower_bound_2 hK hN.witness_exponent_floor
  have quadratic_fourier_bound : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.witness_exponent_floor : ℝ)⌉₊ + 1) ≤ S.sum_abs_finset := by
    rw [hN.sum_abs_finset]; exact Nat.le_floor (hKr.trans (power_le_fourth_root_of_J height_eq_one_when_in_ring h_pow_le_j))
  have h_sq_le : (S.sum_abs_finset : ℝ) ^ 2 ≤ J := square_le_J_from_fourth_root j_squared_eq_neg_one.le S.sum_abs_ge_one
    (by rw [hN.sum_abs_finset]; exact Nat.floor_le (Real.rpow_nonneg j_squared_eq_neg_one.le _))
  obtain ⟨h_tol_bound_2, h_tol_bound⟩ := inverse_power_bounds_for_large_J (J := J) (by linarith)
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ (Real.rpow_nonneg j_squared_eq_neg_one.le _)
  have zero_character_bounded_denominator : 0 ≤ S.s_bound_2 + max π 0 + J ^ (-1 / 3 : ℝ) := by
    linarith [hN.s_bound_2.1, le_max_right π 0, Real.rpow_nonneg j_squared_eq_neg_one.le (-1 / 3 : ℝ)]
  have integral_valued_implies_bounded_denominator : S.s_bound_2 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) :=
      by linarith [hN.s_bound_2.2]
  obtain ⟨y, evaluate_at_onepoint, h_linear_map, hD, h_mem_3⟩ := main_existence_proof_lattice_approximation S Z z (max π 0)
    (J ^ (-1 / 3 : ℝ)) a _
    (fun α => ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩) hr quadratic_fourier_bound (by linarith)
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hbound : weighted_sum_with_bound S z a ≤
      (1 + 3 / √t) * ∑ α, top_val n S.κ (fun j => a (α, j)) * z α + L ^ 2 * J / t ^ 13 := by
    rw [expand_structured_sum_decomposition, hN.witness_reciprocal_log, add_assoc]
    gcongr
    exact linear_combination_bound_by_L2J_over_t13 t_lower_bound_2 ((h_uniformizer_mem hb20).trans complexification_tensor_lift) j_squared_eq_neg_one.le hN.expr_a_scale_weighted_power_sum.2 ha0 ha
      (Nat.cast_nonneg _) hK hN.degree_bound_formula_smooth_frame_approximation_height_bounds h_sq_le
  have hM : ∑ α, top_val n S.κ (fun j => a (α, j)) * z α ≤
      t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [sum_reindex_with_linear_weight]
    calc _ ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (a x).2
          have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
            have : ((x.2 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast x.2.isLt
            linarith
          have hzx := hN.sizes _ (hz x.1).1
          exact mul_le_mul (mul_le_mul hj (hN.sqrt_three_tau_power_plus_tau_h.2.1.trans hN.sqrt_three_tau_power_plus_tau_h.2.2.2) S.kappa_nonneg
            (by linarith)) hzx.2 ((sq_nonneg t).trans hzx.1) (by positivity)
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hbound' : weighted_sum_with_bound S z a ≤ J ^ 3 / 2 := by
    have h_good_structure_bound : L ≤ 2 * t ^ b := by linarith [one_le_pow₀ (n := b) height_eq_one_when_in_ring]
    have h_det_product_inverse : (t ^ b) ^ 2 * t ^ 7 ≤ J := by
      rw [← pow_mul, ← pow_add]; exact (h_uniformizer_mem (by omega)).trans h_pow_le_j
    exact hbound.trans (weighted_sum_bound_by_J_cubed_over_2 t_lower_bound_2 (by positivity) ((div_le_one (by linarith)).2 hsq) hM
      (by positivity) h_good_structure_bound h_det_product_inverse h_j_ge_400)
  refine ⟨y, evaluate_at_onepoint, h_linear_map.mono (Nat.le_floor hKr), ⟨evaluate_at_onepoint, h_linear_map.mono quadratic_fourier_bound, ?_⟩,
    hD.trans hbound, monotone_in_error_params_proof S Z _ y _ _ _ _ _ _ h_mem_3 ?_ le_rfl ?_⟩
  · rw [hN.eval_with_offset]; linarith [pow_pos j_squared_eq_neg_one 3]
  · have h_j_pow_le_one : J ^ (-7 / 8 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    rw [← Finset.sum_div]
    exact inverse_fifth_root_bound t_lower_bound_2 ((h_uniformizer_mem (by omega)).trans complexification_tensor_lift) ha0 (Nat.cast_nonneg _) hK hN.expr_b_scale_weighted_power_sum
      (third_component_2 _ zero_character_bounded_denominator integral_valued_implies_bounded_denominator)
      (pred_trace.trans (by linarith [h_j_pow_le_one]))
  · rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
    nlinarith [pow_pos j_squared_eq_neg_one 2]

end multivariate_polynomial_homogeneous.lattice_approximation
