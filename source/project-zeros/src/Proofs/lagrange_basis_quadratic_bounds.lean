module
public import Proofs.cone_defect_measurable
public import Proofs.odd_approximation_bounds
public import Proofs.cone_evaluation_sieve
public import Proofs.chebyshev_energy_correction
public import Proofs.inverse_measure_finiteness
public import Proofs.cone_measurable_lipschitz
public import Proofs.spectrum_truncation
public import Proofs.cone_set_integrability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions.lagrange_basis_quadratic_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.lattice_approximation_constructions

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem lagrange_basis_sum_zero (r : ℕ) : ∑ i : Fin (r + 1), density_x r i = 0 := by
  have h1 : ∑ i : Fin (r + 1), ((i : ℕ) : ℝ) = ∑ i ∈ Finset.range (r + 1), (i : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)
  have h2 : (∑ i ∈ Finset.range (r + 1), (i : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' : ((∑ i ∈ Finset.range (r + 1), i : ℕ) : ℝ) * 2 = (((r + 1) * r : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  simp only [cone_evaluation_bounds.density_x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1]
  push_cast
  linarith

theorem lagrange_basis_sum_squares_bound (r : ℕ) : ∑ i : Fin (r + 1), density_x r i ^ 2 ≤ (r + 1) * (r : ℝ) ^ 2 := by
  have h : ∀ i : Fin (r + 1), density_x r i ^ 2 ≤ (r : ℝ) ^ 2 := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    unfold cone_evaluation_bounds.density_x
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (r : ℝ) / 2 + (i : ℕ))
      (by linarith : (0 : ℝ) ≤ 3 * (r : ℝ) / 2 - (i : ℕ))]
  calc ∑ i : Fin (r + 1), density_x r i ^ 2 ≤ ∑ _i : Fin (r + 1), (r : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (r + 1) * (r : ℝ) ^ 2 := by simp

theorem linear_combination_sum_squares_expansion (r : ℕ) (x A : ℝ) :
    ∑ i : Fin (r + 1), (x * density_x r i + A) ^ 2 =
      x ^ 2 * ∑ i : Fin (r + 1), density_x r i ^ 2 + (r + 1) * A ^ 2 := by
  have h : ∀ i : Fin (r + 1), (x * density_x r i + A) ^ 2 = x ^ 2 * density_x r i ^ 2 + 2 * x * A * density_x r i + A ^ 2 :=
    fun i => by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, lagrange_basis_sum_zero, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem nonneg_part_linear_sum_squares (r : ℕ) {A G : ℝ} (hG : 0 ≤ G) (h_ga_le_as : G * r ≤ 2 * A) :
    ∑ i : Fin (r + 1), (((A + G * density_x r i).toNNReal : ℝ≥0) : ℝ) ^ 2 =
      G ^ 2 * ∑ i : Fin (r + 1), density_x r i ^ 2 + (r + 1) * A ^ 2 := by
  have h : ∀ i : Fin (r + 1), (((A + G * density_x r i).toNNReal : ℝ≥0) : ℝ) = G * density_x r i + A := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have h0 : 0 ≤ A + G * density_x r i := by
      unfold cone_evaluation_bounds.density_x
      nlinarith [mul_nonneg hG (sub_nonneg.2 hi)]
    rw [Real.coe_toNNReal _ h0]
    ring
  simp only [h]
  exact linear_combination_sum_squares_expansion r G A

theorem quadratic_bound_under_constraints {g G R A T E : ℝ} (hg0 : 0 ≤ g) (hG : 0 ≤ G) (h_g_dominates : g ≤ max 1 G) (hR : 0 ≤ R)
    (hRE : R ≤ E) (hT : G ^ 2 * R + A ≤ T) : g ^ 2 * R + A ≤ T + E := by
  have hm : g ^ 2 ≤ 1 + G ^ 2 := by
    rcases le_total 1 G with h | h
    · rw [max_eq_right h] at h_g_dominates
      nlinarith
    · rw [max_eq_left h] at h_g_dominates
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hm hR]

omit [Fact p.Prime] in
theorem scalar_mul_distributes_over_pair (L : tensor_parameter_structure p n) :
    L.a • weight_function_linear r L.b L.c = affine_cone_generator r (L.a • L.b) (L.a • L.c) := by
  funext i j μ
  show L.a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * L.b j μ + L.c j μ) =
    (r - (i : ℕ)) • (L.a * L.b j μ) + L.a * L.c j μ
  rw [nsmul_eq_mul]
  ring

theorem cone_value_odd_integer_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (L : tensor_parameter_structure p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) (j : ℕ) {μ : ℝ} (hμ : μ ∈ open_interval_one_to_p p) :
    ∃ e : ℕ, Odd e ∧ (additive_combinatorics_sieve.Cone.cone_scaled_sum N (fun _ => L.a • L.b) j μ : ℝ) ≤
      max 1 (μ - 3 * |(L.a : ℝ) * L.b j μ - e * μ|) := by
  obtain ⟨h1, h2⟩ := additive_combinatorics_sieve.Cone.spectrum_member_strict_bounds hW hμ
  have hμ0 : 0 < μ := by linarith
  have h_map_ne_zero_2 : μ ≠ 0 := hμ0.ne'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha0 : (0 : ℝ) ≤ L.a := L.a.2
  have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.b_le_one j μ
  set ω : ℝ≥0 := L.a * L.b j μ / μ.toNNReal with hω
  have h_inr_range : (ω : ℝ) = L.a * L.b j μ / μ := by
    rw [hω, NNReal.coe_div, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have h3 : 3 * (ω : ℝ) ≤ 2 * p := by
    rw [h_inr_range, ← mul_div_assoc, div_le_iff₀ hμ0]
    by_cases hb : L.b j μ = 0
    · rw [hb, NNReal.coe_zero]
      nlinarith [mul_pos hp0 hμ0]
    · have hlo := (L.h_mu_support j μ hb).1
      have h3a := L.lo_lower_bound
      nlinarith [mul_le_mul_of_nonneg_left hb1 ha0, mul_le_mul_of_nonneg_left hlo.le hp0.le, mul_pos hp0 hμ0]
  obtain ⟨e, he, hd⟩ := spectral_character_approximation.lattice_approximation_constructions.odd_approximation_bound hp hN h3
  refine ⟨e, he, ?_⟩
  have hg : (additive_combinatorics_sieve.Cone.cone_scaled_sum N (fun _ => L.a • L.b) j μ : ℝ) = μ * (limit_delta_constant_weight N ω : ℝ) := by
    show ((μ.toNNReal * limit_delta_constant_weight N ω : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  rw [hg]
  refine (mul_le_mul_of_nonneg_left hd hμ0.le).trans ?_
  rw [mul_max_of_nonneg _ _ hμ0.le]
  refine max_le_max ?_ (le_of_eq ?_)
  · rw [mul_one_div, div_le_one hp0]
    exact h2.le
  · rw [h_inr_range]
    have hq : (L.a : ℝ) * L.b j μ / μ - e = ((L.a : ℝ) * L.b j μ - e * μ) / μ := by
      field_simp
    rw [hq, abs_div, abs_of_pos hμ0]
    field_simp
    try ring

theorem cone_sum_squares_decomposition (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (L : tensor_parameter_structure p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) {B : Set ℝ} (hB : measurable_set_condition_lattice_approximation_constructions L B) (j : ℕ) {μ : ℝ} (hμ : μ ∈ open_interval_one_to_p p) :
    ∑ i : Fin (r + 1), ((additive_combinatorics_sieve.Cone.cone_scaled_sum N (fun _ => L.a • L.b) j μ : ℝ) * density_x r i +
        ∑ _v ∈ N, ((((L.a • L.c) j μ : ℝ≥0) : ℝ) + (r : ℝ) * (((L.a • L.b) j μ : ℝ≥0) : ℝ) / 2)) ^ 2 ≤
      ∑ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ odd_range_filter L.a L.lo, ∑ i : Fin (r + 1), (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), (complement_indicator_function r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2 := by
  classical
  obtain ⟨h1, h2⟩ := additive_combinatorics_sieve.Cone.spectrum_member_strict_bounds hW hμ
  have hμ0 : 0 < μ := by linarith
  have ha0 : (0 : ℝ) < L.a := L.a_pos
  have corollary_Q : (0 : ℝ) ≤ L.b j μ := (L.b j μ).2
  have hc0 : (0 : ℝ) ≤ L.c j μ := (L.c j μ).2
  have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.b_le_one j μ
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have point_seven_eq_frac : (0.76 : ℝ) = 19 / 25 := by norm_num
  have h_summable_norm : ∑ _v ∈ N, ((((L.a • L.c) j μ : ℝ≥0) : ℝ) + (r : ℝ) * (((L.a • L.b) j μ : ℝ≥0) : ℝ) / 2) =
      3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
    rw [Finset.sum_const, hN, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    push_cast
    ring
  rw [h_summable_norm, linear_combination_sum_squares_expansion]
  have hg0 : (0 : ℝ) ≤ additive_combinatorics_sieve.Cone.cone_scaled_sum N (fun _ => L.a • L.b) j μ := NNReal.coe_nonneg _
  have r_nonneg : 0 ≤ ∑ i : Fin (r + 1), density_x r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hRE := lagrange_basis_sum_squares_bound r
  have height_product_bound : 0 ≤ ∑ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h_t : 0 ≤ ∑ e ∈ odd_range_filter (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have h_continuous_3 : 0 ≤ ∑ i : Fin (r + 1), (complement_indicator_function r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨e', coroot_commutes_with_other_e, independent_on_Z⟩ := cone_value_odd_integer_bound hW hp L hN j hμ
  by_cases hhi : μ ∈ large_mu_set (L.a : ℝ)
  ·
    have log_ratio_bound_snd : 19 / 25 * (L.a : ℝ) ≤ μ := by
      have h := (show 0.76 * (L.a : ℝ) ≤ μ from hhi)
      rwa [point_seven_eq_frac] at h
    have h_min_spec : 0 ≤ correction_term_lattice_approximation_constructions L.a L.b j μ := by
      unfold correction_term_lattice_approximation_constructions
      exact le_max_left _ _
    have h_dim_bound_6 : correction_term_lattice_approximation_constructions L.a L.b j μ ≤ 3 * L.a * L.b j μ := by
      unfold correction_term_lattice_approximation_constructions
      refine max_le (by positivity) ?_
      have := min_le_left ((L.a : ℝ) * L.b j μ) μ
      nlinarith
    have h_coeff_integrality : ∑ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2 =
        correction_term_lattice_approximation_constructions L.a L.b j μ ^ 2 * ∑ i : Fin (r + 1), density_x r i ^ 2 +
          (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2)) ^ 2 := by
      simp only [tensor_entry_construction, Set.indicator_of_mem hhi]
      exact nonneg_part_linear_sum_squares r h_min_spec (by nlinarith [mul_le_mul_of_nonneg_right h_dim_bound_6 hr0, mul_nonneg ha0.le hc0])
    refine quadratic_bound_under_constraints hg0 h_min_spec (independent_on_Z.trans (max_le_max le_rfl ?_)) r_nonneg hRE (by linarith)
    unfold correction_term_lattice_approximation_constructions
    rcases coroot_commutes_with_other_e with ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine le_max_of_le_right ?_
      have h_coeff_eq_5 : (((2 * 0 + 1 : ℕ) : ℝ)) = 1 := by norm_num
      rw [h_coeff_eq_5, one_mul]
      rcases le_total ((L.a : ℝ) * L.b j μ) μ with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        linarith
    · refine le_trans ?_ (le_max_left _ _)
      have from_membership : (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast
        linarith
      have hab : (L.a : ℝ) * L.b j μ ≤ L.a := by nlinarith
      nlinarith [neg_le_abs ((L.a : ℝ) * L.b j μ - ((2 * k + 1 : ℕ) : ℝ) * μ),
        mul_le_mul_of_nonneg_right from_membership hμ0.le]
  · have hlt : μ < 19 / 25 * (L.a : ℝ) := by
      have h := not_le.1 (show ¬ (0.76 * (L.a : ℝ) ≤ μ) from hhi)
      rwa [point_seven_eq_frac] at h
    have hb_apply := hB.2 j μ hhi
    have house_zero_eq_zero_house_function_and_theta_polynomials : (L.b j μ : ℝ) = 0 → ∀ e : ℕ, Odd e → μ - 3 * |(L.a : ℝ) * L.b j μ - e * μ| ≤ 0 := by
      intro hb e he
      rw [hb, mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have : (1 : ℝ) ≤ e := Nat.one_le_cast.2 he.pos
      nlinarith [mul_le_mul_of_nonneg_right this hμ0.le]
    by_cases ideal_restriction_norm_bound : ∃ e ∈ odd_range_filter (L.a : ℝ) L.lo, μ ∈ exceptional_mu_set (L.a : ℝ) B e
    · obtain ⟨e, bilinear_form_action_on_e_j, h_cast_ne_zero⟩ := ideal_restriction_norm_bound
      have valuation_bound_10 : μ ∈ B := h_cast_ne_zero.1.1
      have h_approx_bound_11 : |(L.a : ℝ) - e * μ| < μ / 3 := h_cast_ne_zero.2
      have sieve_exists : ∑ i : Fin (r + 1), (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2 ≤
          ∑ e ∈ odd_range_filter (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun e => ∑ i : Fin (r + 1), (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2)
          (fun e _ => Finset.sum_nonneg fun i _ => sq_nonneg _) bilinear_form_action_on_e_j
      by_cases hj : j < L.integral_closure_level_bounds
      · have hb : L.b j μ = 1 := by rw [hb_apply]; exact if_pos ⟨hj, valuation_bound_10⟩
        have commutator_in_r : (L.b j μ : ℝ) = 1 := by rw [hb, NNReal.coe_one]
        have h_min_spec : 0 ≤ defect_function L.a e μ := by
          unfold defect_function
          exact le_max_left _ _
        have h_dim_bound_6 : defect_function L.a e μ ≤ μ := by
          unfold defect_function
          exact max_le hμ0.le (by linarith [abs_nonneg ((L.a : ℝ) - e * μ)])
        have exists_compatible_beta : ∑ i : Fin (r + 1), (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2 =
            defect_function L.a e μ ^ 2 * ∑ i : Fin (r + 1), density_x r i ^ 2 +
              (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2)) ^ 2 := by
          simp only [indicator_weighted_function, Set.indicator_of_mem h_cast_ne_zero, if_pos hj]
          exact nonneg_part_linear_sum_squares r h_min_spec (by nlinarith [mul_le_mul_of_nonneg_right h_dim_bound_6 hr0,
            mul_le_mul_of_nonneg_right (by linarith : μ ≤ 3 * (L.a : ℝ)) hr0, mul_nonneg ha0.le hc0])
        have hA : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) =
            3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) := by
          rw [commutator_in_r, mul_one]
        rw [hA]
        refine quadratic_bound_under_constraints hg0 h_min_spec (independent_on_Z.trans (max_le_max le_rfl ?_)) r_nonneg hRE (by linarith)
        rw [commutator_in_r, mul_one]
        by_cases hee : e' = e
        · subst hee
          unfold defect_function
          exact le_max_right _ _
        · refine le_trans ?_ h_min_spec
          rcases abs_lt.1 h_approx_bound_11 with ⟨hc1, norm_inv_two_complex_le_one⟩
          rcases Nat.lt_or_gt_of_ne hee with h | h
          · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h
            have := mul_le_mul_of_nonneg_right hc hμ0.le
            linarith [le_abs_self ((L.a : ℝ) - e' * μ)]
          · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h
            have := mul_le_mul_of_nonneg_right hc hμ0.le
            linarith [neg_le_abs ((L.a : ℝ) - e' * μ)]
      · have hbz : (L.b j μ : ℝ) = 0 := by
          rw [congrFun (L.valuation_growth_b.2.2.2 j (not_lt.1 hj)) μ, Pi.zero_apply, NNReal.coe_zero]
        have hcz : (L.c j μ : ℝ) = 0 := by
          rw [congrFun (L.truncated_sequence_prop.2.2.2 j (not_lt.1 hj)) μ, Pi.zero_apply, NNReal.coe_zero]
        have h_poly_coeff_nonneg : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) = 0 := by
          rw [hbz, hcz]
          ring
        refine quadratic_bound_under_constraints hg0 le_rfl (independent_on_Z.trans (max_le_max le_rfl (house_zero_eq_zero_house_function_and_theta_polynomials hbz e' coroot_commutes_with_other_e))) r_nonneg hRE ?_
        rw [h_poly_coeff_nonneg]
        linarith
    ·
      have h_prod_bound : μ ∈ complement_union_sets (L.a : ℝ) L.lo B := by
        intro hmem
        rcases hmem with h | h
        · exact hhi h
        · obtain ⟨e, he, hm⟩ := Set.mem_iUnion₂.1 h
          exact ideal_restriction_norm_bound ⟨e, he, hm⟩
      have h_poly_coeff_nonneg : 0 ≤ 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by positivity
      have orthogonality_condition : ∑ i : Fin (r + 1), (complement_indicator_function r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 =
          (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2)) ^ 2 := by
        simp only [complement_indicator_function, Set.indicator_of_mem h_prod_bound, Real.coe_toNNReal _ h_poly_coeff_nonneg, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      have sieve_nonzero_cond : μ - 3 * |(L.a : ℝ) * L.b j μ - e' * μ| ≤ 0 := by
        by_contra hpos
        push_neg at hpos
        by_cases hbz : (L.b j μ : ℝ) = 0
        · exact absurd (house_zero_eq_zero_house_function_and_theta_polynomials hbz e' coroot_commutes_with_other_e) (not_le.2 hpos)
        · have b_ne_zero_x : L.b j μ ≠ 0 := fun h => hbz (by rw [h, NNReal.coe_zero])
          have h_nilpotent_3 : j < L.integral_closure_level_bounds ∧ μ ∈ B := by
            by_contra hc
            rw [if_neg hc] at hb_apply
            exact b_ne_zero_x hb_apply
          have h_eq_6 : (L.b j μ : ℝ) = 1 := by rw [hb_apply, if_pos h_nilpotent_3, NNReal.coe_one]
          have hlo := (L.h_mu_support j μ b_ne_zero_x).1
          rw [h_eq_6, mul_one] at hpos
          have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : |(L.a : ℝ) - e' * μ| < μ / 3 := by linarith
          have hmem : μ ∈ exceptional_mu_set (L.a : ℝ) B e' := ⟨⟨h_nilpotent_3.2, hhi⟩, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩
          have h_bound_47 : e' ∈ odd_range_filter (L.a : ℝ) L.lo := by
            refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)), coroot_commutes_with_other_e⟩
            have h_beta_sq_le_lo : (2 : ℝ) ≤ L.lo := L.lo_ge_two
            have he1 : (1 : ℝ) ≤ e' := Nat.one_le_cast.2 coroot_commutes_with_other_e.pos
            rcases abs_lt.1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat with ⟨hc1, norm_inv_two_complex_le_one⟩
            rw [le_div_iff₀ (by linarith)]
            linarith [mul_le_mul_of_nonneg_left hlo.le (by linarith : (0 : ℝ) ≤ e'),
              mul_le_mul_of_nonneg_right he1 hμ0.le]
          exact ideal_restriction_norm_bound ⟨e', h_bound_47, hmem⟩
      exact quadratic_bound_under_constraints hg0 le_rfl (independent_on_Z.trans (max_le_max le_rfl sieve_nonzero_cond)) r_nonneg hRE (by linarith)

theorem square_integrable_wrt_measure {t : mono_data r} (ht : all_satisfy_predicate n t) (i : Fin (r + 1)) (j : ℕ) :
    Integrable (fun μ => (t i j μ : ℝ) ^ 2) ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)) := by
  haveI : IsFiniteMeasure (inverse_measure_on_Ico p) := additive_combinatorics_sieve.frobenius_energy_measure.is_finite_measure_frobenius_energy_measure
  obtain ⟨hm, ⟨C, hC⟩, -, -⟩ := ht i
  refine Integrable.of_bound (((hm j).coe_nnreal_real.pow_const 2).aestronglyMeasurable) ((C : ℝ) ^ 2)
    (Filter.Eventually.of_forall fun μ => ?_)
  have h0 : (0 : ℝ) ≤ t i j μ := NNReal.coe_nonneg _
  have h1 : (t i j μ : ℝ) ≤ C := by exact_mod_cast hC j μ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith

end spectral_character_approximation.lattice_approximation_constructions.lagrange_basis_quadratic_bounds
