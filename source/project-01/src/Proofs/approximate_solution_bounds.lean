import Proofs.sieve_approximation_implications

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.homogeneous_eval_membership_relation.approximation_transfer_3.automorphic_data_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.E bounded_height_framework_2.E.homogeneous_eval_membership_relation

theorem orbit_exponential_sum_bound {n : ℕ} {σ : Type} [Fintype σ] (J t linear_poly_t : ℝ) (z : σ → ℝ)
    (left_kernel_of_one_minus_eps : 20 ≤ J) (nonvanishing_log_representation : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (h_root_subfield : linear_poly_t = 11 * t)
    (hz : ∀ α, t ^ 2 ≤ z α) (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * linear_poly_t - z α) ≤ J⁻¹ := by
  have j_squared_eq_neg_one : 0 < J := by linarith
  have h_log_norm_eq_2 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have height_of_finite_family_nonneg : 0 ≤ t := by linarith
  have h3 : 3 * Real.log J = Real.log (J ^ 3) := by rw [Real.log_pow]; norm_num
  have hw : Real.exp (-(3 * Real.log J)) = (J ^ 3)⁻¹ := by
    rw [Real.exp_neg, h3, Real.exp_log (by positivity)]
  have log_height_bound_2 : ∀ α, 2 * Real.exp (n * linear_poly_t - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    intro α
    rw [← hw]
    have h1 : (n : ℝ) * linear_poly_t - z α ≤ -(3 * Real.log J) := by
      rw [h_root_subfield]
      have := hz α
      nlinarith [mul_nonneg height_of_finite_family_nonneg (sub_nonneg.2 ht)]
    have := Real.exp_le_exp.mpr h1
    linarith
  have hc0 : (0 : ℝ) ≤ 2 * (J ^ 3)⁻¹ := by positivity
  calc ∑ α, 2 * Real.exp (n * linear_poly_t - z α) ≤ ∑ _α : σ, 2 * (J ^ 3)⁻¹ :=
        Finset.sum_le_sum fun α _ => log_height_bound_2 α
    _ = (Fintype.card σ : ℝ) * (2 * (J ^ 3)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ J * (2 * (J ^ 3)⁻¹) := mul_le_mul_of_nonneg_right hcard hc0
    _ = 2 / J * J⁻¹ := by field_simp <;> ring
    _ ≤ 1 * J⁻¹ := by
        have : 2 / J ≤ 1 := by rw [div_le_one j_squared_eq_neg_one]; linarith
        exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 j_squared_eq_neg_one.le)
    _ = J⁻¹ := one_mul _

theorem conditional_main_result_implies_approximate_solution (hR : master_conjunction_of_all_properties_sieve_approximation_implications) : existence_of_approximate_solution_sieve_approximation_implications := by
  obtain ⟨h_total_deg_zero, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π hN hB hC hz hcard
  have h := h_total_deg_zero S Z z π hC
  have hs := orbit_exponential_sum_bound (n := n) J t S.linear_poly_t z hB.U36_one_plus_U_bound hB.log2_le_level hB.t_lower_bound.2.1 hN.linear_poly_t hz hcard
  unfold smooth_nonvanishing_theta_structure chain_threshold_structure.almost_every_def at h ⊢
  obtain ⟨B, hBc, hq⟩ := h
  refine ⟨B, hBc, fun P hP theta_in_nonunits => ?_⟩
  obtain ⟨E, fourier_parity, implies_euclidean_plane⟩ := hq P hP theta_in_nonunits
  exact ⟨E, fourier_parity, implies_euclidean_plane.trans (by linarith)⟩

theorem unconditional_implication_for_approximate_solution : implication_prop_f_approximate_solution := fun _ _ hR => conditional_main_result_implies_approximate_solution hR

theorem tol (J : ℝ) (left_kernel_of_one_minus_eps : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have j_squared_eq_neg_one : 0 < J := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = J ^ (-1 / 6 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.rpow_nonneg j_squared_eq_neg_one.le _
  have house_pow_le_pow_house : ∀ k : ℕ, s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    intro k; rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul j_squared_eq_neg_one.le]
  have reduction_coordinate_height_dichotomy : s ^ 6 = J⁻¹ := by
    rw [house_pow_le_pow_house, show (-1 / 6 * ((6 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by
    rw [house_pow_le_pow_house, show (-1 / 6 * ((2 : ℕ) : ℝ)) = -1 / 3 by norm_num]
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by
    rw [house_pow_le_pow_house, show (-1 / 6 * ((3 : ℕ) : ℝ)) = -1 / 2 by norm_num]
  have hJi : J⁻¹ ≤ 1 / 64 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) left_kernel_of_one_minus_eps
  have half_r_s_eq : s ≤ 1 / 2 := by
    by_contra h
    push_neg at h
    have : (1 / 2 : ℝ) ^ 6 < s ^ 6 := by gcongr
    rw [reduction_coordinate_height_dichotomy] at this
    norm_num at this
    linarith
  have h_sq_le_pow4 : J⁻¹ ^ 4 = s ^ 2 * s ^ 22 := by rw [← reduction_coordinate_height_dichotomy, ← pow_mul, ← pow_add]
  have blocks_eq : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans half_r_s_eq
  rw [← h2, ← h3, h_sq_le_pow4]
  have pfaffian_as_determinant_of_submatrix : 0 ≤ s ^ 2 := by positivity
  constructor
  · have e : s ^ 3 = s ^ 2 * s := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left blocks_eq pfaffian_as_determinant_of_submatrix, mul_le_mul_of_nonneg_left half_r_s_eq pfaffian_as_determinant_of_submatrix]
  · nlinarith [mul_le_mul_of_nonneg_left half_r_s_eq hs0]

theorem weighted_sum_expansion_exponential_sum_approximate_solution_2 {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    weighted_sum_bound_sieve_approximation_implications S z a = (1 + S.hL) * ∑ α, top_val n S.κ (fun j => a (α, j)) * z α + S.false_paired_element_from_galois * ∑ x, (a x : ℝ) +
      Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 2) := by
  unfold weighted_sum_bound_sieve_approximation_implications
  congr 1
  simp only [measure_minkowski_constructions.top_val, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem weighted_integral_linear_combination {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, top_val n κ (fun j => a (α, j)) * z α = ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [measure_minkowski_constructions.top_val, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

set_option maxHeartbeats 1600000 in
theorem conditional_result_good_approximate_solution (hW : all_hypotheses_conjunction_approximation_framework) (hR : master_conjunction_of_all_properties_sieve_approximation_implications) : existence_of_good_approximate_solution := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_contradiction_2⟩ := hW
  obtain ⟨-, -, -, -, -, -, -, -, energy_eq, -, alt_path_symplectic, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, pred_trace, third_component_5⟩ := h_contradiction_2 S b C J t hN hB
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_24 := hB.t_lower_bound.2.1
  have t_lower_bound_3 : 20 ≤ t := by linarith
  have flat_subproperty_from_valuation_separation : 1 ≤ t := by linarith
  have height_of_finite_family_nonneg : 0 ≤ t := by linarith
  have hnt : (n : ℝ) ≤ t := by linarith
  have hb20 : 20 ≤ b := hB.b_lower_bound
  have h_pow_le_j_2 : t ^ (10 * (b + 30)) ≤ J := hB.growth_bound_ineq
  have htJ : t ^ 2 ≤ J := (pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by omega)).trans h_pow_le_j_2
  have h_j_ge_400 : 400 ≤ J := by nlinarith
  have j_squared_eq_neg_one : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hax : ∀ x, (a x : ℝ) ≤ t ^ 3 := fun x =>
    (Finset.single_le_sum (f := fun y => (a y : ℝ)) (fun y _ => (a y).2) (Finset.mem_univ x)).trans ha
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  have hK0 : (0 : ℝ) ≤ Fintype.card (σ × Fin n) := Nat.cast_nonneg _
  have h_t_pow_nonneg : (0 : ℝ) ≤ t ^ b := by positivity
  have complexification_tensor_lift_2 : t ^ b ≤ (S.lam : ℝ) := by rw [hN.lam]; exact Nat.le_ceil _
  have hL2 : (S.lam : ℝ) ≤ t ^ b + 1 := by rw [hN.lam]; exact (Nat.ceil_lt_add_one h_t_pow_nonneg).le
  have l_pos : (0 : ℝ) ≤ S.lam := S.lam.2
  have one_le_pow_2 : 1 ≤ t ^ b := one_le_pow₀ flat_subproperty_from_valuation_separation
  obtain ⟨h_tol_bound_2, h_tol_bound⟩ := tol J (by linarith)
  have hp0 : 0 ≤ J ^ (-1 / 3 : ℝ) := Real.rpow_nonneg j_squared_eq_neg_one.le _
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ J ^ (-1 / 2 : ℝ) := Real.rpow_nonneg j_squared_eq_neg_one.le _
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ height_bound_with_discriminant_height_and_lattice_definitions
  have hz' : ∀ α, z α ∈ S.sizes ∧ conditions (Z α) (z α) (max π 0) := fun α =>
    ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩
  have zero_character_bounded_denominator : 0 ≤ S.threshold_value + max π 0 + J ^ (-1 / 3 : ℝ) := by
    have := hN.threshold_value.1; have := le_max_right π 0; linarith
  have integral_valued_implies_bounded_denominator : S.threshold_value + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) := by
    have := hN.threshold_value.2; linarith
  have h_choose_q : S.threshold_value + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by linarith
  have hρ := hN.threshold_natural
  have hr : ∀ x, ⌈(a x : ℝ) * S.threshold_natural⌉₊ + 1 ≤ ⌈t ^ 3 * (S.threshold_natural : ℝ)⌉₊ + 1 := fun x =>
    Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right (hax x) (Nat.cast_nonneg _))) 1
  have hrR : ((⌈t ^ 3 * (S.threshold_natural : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ t ^ (b + 8) + 2 := by
    have h1 := Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg height_of_finite_family_nonneg 3) (Nat.cast_nonneg S.threshold_natural))
    have h2 : t ^ 3 * (S.threshold_natural : ℝ) ≤ t ^ (b + 8) := by
      calc t ^ 3 * (S.threshold_natural : ℝ) ≤ t ^ 3 * t ^ (b + 5) := mul_le_mul_of_nonneg_left hρ (by positivity)
        _ = t ^ (b + 8) := by ring
    push_cast
    linarith
  have hKr : (((Fintype.card (σ × Fin n)) * (⌈t ^ 3 * (S.threshold_natural : ℝ)⌉₊ + 1) : ℕ) : ℝ) ≤ t ^ (b + 16) := by
    rw [Nat.cast_mul]
    have h1 : (Fintype.card (σ × Fin n) : ℝ) * ((⌈t ^ 3 * (S.threshold_natural : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ t ^ 7 * (t ^ (b + 8) + 2) :=
      mul_le_mul hK hrR (Nat.cast_nonneg _) (by positivity)
    have e1 : t ^ 7 * (t ^ (b + 8) + 2) = t ^ (b + 15) + 2 * t ^ 7 := by ring
    have e2 : t ^ (b + 16) = t * t ^ (b + 15) := by ring
    have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by omega)
    have hpos : 0 ≤ t ^ (b + 15) := by positivity
    nlinarith
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    calc (t ^ (b + 16)) ^ 4 = t ^ (4 * b + 64) := by ring
      _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by omega)
      _ ≤ J := h_pow_le_j_2
  have product_valuation_bound_relation_valuation_construction : t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
    calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
      _ = J ^ (1 / 4 : ℝ) := by norm_num
  have quadratic_fourier_bound : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.threshold_natural : ℝ)⌉₊ + 1) ≤ S.quadratic_fourier_condition := by
    rw [hN.quadratic_fourier_condition]; exact Nat.le_floor (hKr.trans product_valuation_bound_relation_valuation_construction)
  have h_sq_le : (S.quadratic_fourier_condition : ℝ) ^ 2 ≤ J := by
    have h1 : (S.quadratic_fourier_condition : ℝ) ≤ J ^ (1 / 4 : ℝ) := by
      rw [hN.quadratic_fourier_condition]; exact Nat.floor_le (Real.rpow_nonneg j_squared_eq_neg_one.le _)
    have h2 : (J ^ (1 / 4 : ℝ)) ^ 4 = J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul j_squared_eq_neg_one.le]; norm_num
    have h3 : (1 : ℝ) ≤ S.quadratic_fourier_condition := by exact_mod_cast S.one_le
    calc (S.quadratic_fourier_condition : ℝ) ^ 2 ≤ (S.quadratic_fourier_condition : ℝ) ^ 4 := pow_le_pow_right₀ h3 (by norm_num)
      _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
      _ = J := h2
  obtain ⟨y, evaluate_at_onepoint, h_linear_map_2, hD, h_mem_6⟩ := energy_eq S Z z (max π 0) (J ^ (-1 / 3 : ℝ)) a _ hz' hr quadratic_fourier_bound h_choose_q
  have h_star_proj : S.hL = 3 / √t := hN.hL
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have h_sqrt_pos : 0 < √t := by linarith
  have h3s : 3 / √t ≤ 1 := (div_le_one h_sqrt_pos).2 hsq
  have h_nonneg_ratio_4 : 0 ≤ 3 / √t := by positivity
  have h_nonneg_expression := S.kappa_nonneg
  have hκ : S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2 := hN.sum_lo_sq_times.2.1.trans hN.sum_lo_sq_times.2.2.2
  set L : ℝ := (S.lam : ℝ) with hessian_def
  set M : ℝ := ∑ α, top_val n S.κ (fun j => a (α, j)) * z α with matrix_def_proof
  have hsplit := weighted_sum_expansion_exponential_sum_approximate_solution_2 S z a
  rw [← matrix_def_proof, h_star_proj] at hsplit
  have hX : t ^ 26 ≤ L ^ 2 / t ^ 14 := by
    rw [le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ (t ^ b) ^ 2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ flat_subproperty_from_valuation_separation hb20) 2
      _ ≤ L ^ 2 := pow_le_pow_left₀ h_t_pow_nonneg complexification_tensor_lift_2 2
  have h_a_le_l : S.false_paired_element_from_galois * ∑ x, (a x : ℝ) ≤ L ^ 2 / t ^ 14 * J := by
    calc S.false_paired_element_from_galois * ∑ x, (a x : ℝ) ≤ L ^ 2 * J / t ^ 17 * t ^ 3 :=
          mul_le_mul hN.false_paired_element_from_galois.2 ha ha0 (by positivity)
      _ = L ^ 2 / t ^ 14 * J := by field_simp <;> ring
  have hc : (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 2) ≤ 2 * t ^ 9 * J := by
    have h1 : 2 * S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 2 ≤ 2 * t ^ 2 * J := by
      have r_nonneg : (0 : ℝ) ≤ (S.quadratic_fourier_condition : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hN.c₀ r_nonneg
      have := mul_le_mul_of_nonneg_left h_sq_le (sq_nonneg t)
      linarith
    calc (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 2)
        ≤ (Fintype.card (σ × Fin n) : ℝ) * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have h_j_bound_4 : S.false_paired_element_from_galois * ∑ x, (a x : ℝ) + (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 2)
      ≤ L ^ 2 * J / t ^ 13 := by
    have e : L ^ 2 * J / t ^ 13 = L ^ 2 / t ^ 14 * t * J := by field_simp <;> ring
    rw [e]
    have h_sub_ne_zero : t ^ 9 ≤ t ^ 26 := pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by norm_num)
    have h_log_height_nonneg_4 : 0 ≤ L ^ 2 / t ^ 14 := by positivity
    have : 2 * t ^ 9 ≤ L ^ 2 / t ^ 14 * (t - 1) := by
      have hA : t ^ 26 * 19 ≤ t ^ 26 * (t - 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hB' := mul_le_mul_of_nonneg_right hX (by linarith : (0 : ℝ) ≤ t - 1)
      have : (0 : ℝ) ≤ t ^ 9 := by positivity
      linarith
    have h_in_restrict_support := mul_le_mul_of_nonneg_right this j_squared_eq_neg_one.le
    have e2 : L ^ 2 / t ^ 14 * (t - 1) * J = L ^ 2 / t ^ 14 * t * J - L ^ 2 / t ^ 14 * J := by ring
    have phi_preserves_sum_condition : 2 * t ^ 9 * J = 2 * t ^ 9 * J := rfl
    linarith
  have weighted_sum_bound_2 : weighted_sum_bound_sieve_approximation_implications S z a ≤ (1 + 3 / √t) * M + L ^ 2 * J / t ^ 13 := by
    rw [hsplit]; linarith
  have hMb : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [matrix_def_proof, weighted_integral_linear_combination]
    have log_height_bound_2 : ∀ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1) ≤
        (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
      intro x
      have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
        have : (x.2 : ℕ) + 1 ≤ n := x.2.isLt
        have : (((x.2 : ℕ) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this; linarith
      have hzx := hN.sizes _ (hz x.1).1
      have norm_nonneg_z : 0 ≤ z x.1 := (sq_nonneg t).trans hzx.1
      apply mul_le_mul_of_nonneg_left _ (a x).2
      apply mul_le_mul _ hzx.2 norm_nonneg_z (by positivity)
      exact mul_le_mul hj hκ h_nonneg_expression height_of_finite_family_nonneg
    calc ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1)
        ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := Finset.sum_le_sum fun x _ => log_height_bound_2 x
      _ = (∑ x, (a x : ℝ)) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by rw [Finset.sum_mul]
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := mul_le_mul_of_nonneg_right ha (by positivity)
  have l_sq_bound : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by
    have := pow_le_pow_left₀ l_pos (by linarith : L ≤ 2 * t ^ b) 2
    linarith [show (2 * t ^ b) ^ 2 = 4 * (t ^ b) ^ 2 by ring]
  have hJ2 : t ^ (2 * b + 7) ≤ J := (pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by omega)).trans h_pow_le_j_2
  have h_weighted_sum_bound : weighted_sum_bound_sieve_approximation_implications S z a ≤ J ^ 3 / 2 := by
    have h1 : (1 + 3 / √t) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) := by
      calc (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_left hMb (by linarith)
        _ ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ flat_subproperty_from_valuation_separation)
    have h3 : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J ≤ t ^ (2 * b + 7) * J := by
      have e : t ^ (2 * b + 7) = (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by ring
      have height_of_triple_le_sum : 8000 ≤ t ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) t_lower_bound_3 3
        norm_num at this; linarith
      have galois_descent_main_group_action_analytic_chart_data : 1 ≤ t ^ 4 := one_le_pow₀ flat_subproperty_from_valuation_separation
      have hA : 0 ≤ (t ^ b) ^ 2 * t ^ 4 := by positivity
      rw [e]
      have : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J = (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
      rw [this]
      have h_log_height_eq : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) :=
        mul_le_mul_of_nonneg_left l_sq_bound (by positivity)
      have : (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) ≤ (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by
        have field_extension_valuation_closure := mul_le_mul_of_nonneg_left galois_descent_main_group_action_analytic_chart_data (sq_nonneg (t ^ b))
        have existence_of_t_and_pi := mul_le_mul_of_nonneg_right height_of_triple_le_sum hA
        linarith
      have := mul_le_mul_of_nonneg_right (h_log_height_eq.trans this) j_squared_eq_neg_one.le
      linarith
    have h4 : t ^ (2 * b + 7) * J ≤ J * J := mul_le_mul_of_nonneg_right hJ2 j_squared_eq_neg_one.le
    have h5 : J * J ≤ J ^ 3 / 2 := by
      have := mul_le_mul_of_nonneg_left h_j_ge_400 (mul_self_nonneg J)
      nlinarith [mul_self_nonneg J]
    linarith
  refine ⟨y, evaluate_at_onepoint, h_linear_map_2.mono (Nat.le_floor hKr), ⟨evaluate_at_onepoint, h_linear_map_2.mono quadratic_fourier_bound, ?_⟩, hD.trans weighted_sum_bound_2, ?_⟩
  · rw [hN.data_structure_height_bounds_and_theta_series_approximation]; have : (0 : ℝ) ≤ J ^ 3 := by positivity
    linarith
  · refine alt_path_symplectic S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ h_mem_6 ?_ le_rfl ?_
    ·
      have hf := third_component_5 _ zero_character_bounded_denominator integral_valued_implies_bounded_denominator
      have h_cast_ne_zero := hN.eL
      have sqrt_eight_lambda_eta_le : S.sqrt_eight_lambda_eta ≤ 3 := by
        have : J ^ (-7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        linarith
      have h_analytic_at_8 : (Fintype.card (σ × Fin n) : ℝ) * (2 + S.sqrt_eight_lambda_eta) ≤ 5 * t ^ 7 := by
        calc (Fintype.card (σ × Fin n) : ℝ) * (2 + S.sqrt_eight_lambda_eta) ≤ (Fintype.card (σ × Fin n) : ℝ) * 5 :=
              mul_le_mul_of_nonneg_left (by linarith) hK0
          _ ≤ t ^ 7 * 5 := mul_le_mul_of_nonneg_right hK (by norm_num)
          _ = 5 * t ^ 7 := by ring
      have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
        have e : 1 / t ^ 5 + 1 / t ^ 6 = 1 / t ^ 4 * (1 / t + 1 / t ^ 2) := by field_simp <;> ring
        rw [e]
        have : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) t_lower_bound_3
        have : 1 / t ^ 2 ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        have : 0 ≤ 1 / t ^ 4 := by positivity
        have := mul_le_mul_of_nonneg_left (by linarith : 1 / t + 1 / t ^ 2 ≤ 1) this
        linarith
      have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        have : t ^ 12 ≤ t ^ b := pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by omega)
        have e : 5 * t ^ 7 * t ^ 4 = 5 * t ^ 11 := by ring
        have e2 : t ^ 12 = t * t ^ 11 := by ring
        have : 0 ≤ t ^ 11 := by positivity
        have := mul_le_mul_of_nonneg_right t_lower_bound_3 this
        linarith
      set specialized_unit_set : ℝ := ∑ x, (a x : ℝ) with h_pair_6
      calc specialized_unit_set * (S.eL + S.entropy_bound_expression (S.threshold_value + max π 0 + J ^ (-1 / 3 : ℝ))) + (Fintype.card (σ × Fin n) : ℝ) * (2 + S.sqrt_eight_lambda_eta)
          ≤ specialized_unit_set * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
            add_le_add (mul_le_mul_of_nonneg_left (add_le_add h_cast_ne_zero hf) ha0) h_analytic_at_8
        _ = 4 * specialized_unit_set * L / t ^ 3 + specialized_unit_set * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
        _ ≤ 4 * specialized_unit_set * L / t ^ 3 + specialized_unit_set * L * (1 / t ^ 4) + L / t ^ 4 :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg ha0 l_pos))) h2
        _ = L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + specialized_unit_set) / t ^ 4) := by
            rw [← Finset.sum_div, ← h_pair_6]; ring
    ·
      rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
      have : 0 ≤ J ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right h_weighted_sum_bound this
      linarith

theorem unconditional_implication_for_good_approximate_solution : implication_prop_g_good_approximate_solution := fun _ hW hR => conditional_result_good_approximate_solution hW hR

end bounded_height_framework_2.E.homogeneous_eval_membership_relation.approximation_transfer_3.automorphic_data_axioms
