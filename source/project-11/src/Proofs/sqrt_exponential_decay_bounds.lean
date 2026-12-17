import Proofs.real_power_inequalities
import Proofs.prime_factor_eisenstein
import Proofs.density_sieve_conclusions
import Proofs.lattice_approximation_conjunction

open scoped NNReal
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

private theorem sqrt_bound_on_lambda_over_P {t lam P R : ℝ} {b : ℕ} (hb : 20 ≤ b) (hP : 1 ≤ P)
    (ht : 8 * P ≤ t) (is_homogeneous_2 : t ^ b ≤ lam) (hR : R ≤ t ^ (b + 16)) :
    2 + √(12 * R + 8) ≤ lam / P := by
  have height_eq_one_when_in_ring : 1 ≤ t := by linarith
  have hP0 : 0 < P := by linarith
  have product_valuation_bound_relation_valuation_construction : 0 ≤ t ^ b := by positivity
  have pow_k_eq_16 : 1 ≤ t ^ (b + 16) := one_le_pow₀ height_eq_one_when_in_ring
  have hsq : t ^ (b + 16) * t ^ 4 ≤ t ^ b * t ^ b := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ height_eq_one_when_in_ring (by omega)
  have h2 : (8 * P) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
  have h4 : 80 * P ^ 2 ≤ t ^ 4 := by
    nlinarith [mul_le_mul h2 h2 (by positivity) (by positivity),
      mul_le_mul_of_nonneg_left (one_le_pow₀ hP : 1 ≤ P ^ 2) (sq_nonneg P)]
  have h_det_norm_lower_bound : (12 * R + 8) * (2 * P) ^ 2 ≤ lam ^ 2 := by
    have h5 : t ^ b * t ^ b ≤ lam * lam := mul_le_mul is_homogeneous_2 is_homogeneous_2 product_valuation_bound_relation_valuation_construction (product_valuation_bound_relation_valuation_construction.trans is_homogeneous_2)
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ t ^ (b + 16))]
  have hs : √(12 * R + 8) ≤ lam / (2 * P) :=
    Real.sqrt_le_iff.2 ⟨by have := product_valuation_bound_relation_valuation_construction.trans is_homogeneous_2; positivity,
      by rw [div_pow, le_div_iff₀ (by positivity)]; exact h_det_norm_lower_bound⟩
  have hl : 2 ≤ lam / (2 * P) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [le_self_pow₀ height_eq_one_when_in_ring (by omega : b ≠ 0)]
  have e : lam / P = lam / (2 * P) + lam / (2 * P) := by field_simp; ring
  linarith

private theorem sqrt_ratio_bound_diophantine_approximation_construction {lam P n k : ℝ} (hP : 0 < P) (hk : 0 < k)
    (hnk : n * (4 * P ^ 2) ≤ k) (is_homogeneous_2 : 2 * P ≤ lam) : 1 + lam * √(n / k) ≤ lam / P := by
  have hs : √(n / k) ≤ 1 / (2 * P) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ hk (by positivity)]
    nlinarith
  have h1 : lam * √(n / k) ≤ lam / (2 * P) :=
    (mul_le_mul_of_nonneg_left hs (by linarith)).trans_eq (mul_one_div _ _)
  have h2 : 1 ≤ lam / (2 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e : lam / P = lam / (2 * P) + lam / (2 * P) := by field_simp; ring
  linarith

private theorem expanded_sqrt_inequality {m X k R τ e : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hX : X / k ≤ R)
    (hR : 0 ≤ R) (hτ : τ ≤ 1) (he : 2 + √(12 * R + 8) ≤ e) :
    2 * m + √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * e := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : 4 * m * (R + 1) * τ / k ≤ 4 * m ^ 2 * (R + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have a : 0 ≤ 4 * m * (R + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hτ a, mul_le_mul_of_nonneg_left hm a,
      mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 4 * m ^ 2 * (R + 1))]
  have h2 : m ^ 2 * (8 * (X / k) + 4) ≤ m ^ 2 * (8 * R + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
  have hsq : √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * √(12 * R + 8) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith⟩
  nlinarith

private theorem exponential_decay_bound_diophantine_approximation_construction {t J H x : ℝ} (ht : 4000 ≤ t) (left_kernel_of_one_minus_eps : 1 ≤ J)
    (exp_nilpotent_intertiner : Real.exp (-t) ≤ J⁻¹) (hH : H ≤ t) (hx : x ≤ -t ^ 2) :
    H * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have h1 : H * Real.exp x ≤ Real.exp t * Real.exp (-t ^ 2) :=
    mul_le_mul (hH.trans (by linarith [Real.add_one_le_exp t])) (Real.exp_le_exp.2 hx)
      (Real.exp_nonneg _) (Real.exp_nonneg _)
  have h2 : Real.exp t * Real.exp (-t ^ 2) ≤ Real.exp (-t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le left_kernel_of_one_minus_eps (by norm_num)
  linarith

private theorem cardinality_bound_exp_J {u : ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J) (hu : (u : ℝ) ≤ Real.exp J) :
    ht ((u : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have h1 : ht ((u : ℤ), 1) ≤ J := by
    simp only [ht, Int.natAbs_natCast, Int.natAbs_one, Nat.cast_max, Nat.cast_one]
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
    exact max_le hu (Real.one_le_exp (by linarith))
  calc ht ((u : ℤ), 1) ≤ J := h1
    _ = J ^ (1 : ℝ) := (Real.rpow_one J).symm
    _ ≤ J ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le left_kernel_of_one_minus_eps (by norm_num)

namespace construction_hypothesis
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {S : siegel_lemma_data_multivariate_polynomial_homogeneous d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem extract_from_structure (h : construction_hypothesis S b C J t Q) :
    (default_construction S b J t Q).forward_iteration_step := by
  obtain ⟨-, -, sieve_conclusion, -, evaluate_at_onepoint, -, -, matrix_reduction, -⟩ := density_approximation_sieve.all_conclusions_hold
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_approx_monotone, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_nonneg_invariance,
    -⟩ := lattice_approximation.main_conjunction_holds_lattice_approximation
  obtain ⟨-, -, -, -, -, -, -, h_bundle_component, -, -, -, -, hypothesis_component, -⟩ := hypotheses_bundle_holds
  have hN := h.from_parameter_inequality_bounds_2
  obtain ⟨term_udqapp, -, -, -, exp_nilpotent_intertiner⟩ := h.liouville_type_bound
  set K := default_construction S b J t Q
  have h_q_ge_100 : (100 : ℝ) ≤ Q := hN.Q_lower_bound_100
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by linarith
  have h_q_pow_pos : (0 : ℝ) < (Q : ℝ) ^ 60 := by positivity
  have h_matrix_eq_3 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi =>
    (pow_le_pow_right₀ h_q_plus_one_bound hi).trans h.t_lower_bound
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := by linarith
  have h_k_le_d : (K.k : ℝ) = (Q : ℝ) ^ 122 := by simp [K, default_construction]
  have theorem_implies : (K.k : ℝ) ≤ t := h_k_le_d ▸ h_matrix_eq_3 122 (by norm_num)
  have transfer_prop_a : 2 ≤ K.k := hN.nodes.1
  have h_k_pos : 0 < K.k := by omega
  have from_membership : (1 : ℝ) ≤ K.k := by exact_mod_cast h_k_pos
  have hJ1 : (1 : ℝ) ≤ J := hN.J_ge_one
  have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have is_homogeneous_2 : t ^ b ≤ K.lam_constant := by
    change t ^ b ≤ (S.lam : ℝ)
    rw [h.num.lam]
    exact Nat.le_ceil _
  have hE : K.decaying_lambda 60 = K.lam_constant / (Q : ℝ) ^ 60 := rfl
  have z_sub_x_ne_zero : 8 * (Q : ℝ) ^ 60 ≤ t := by
    have e : (Q : ℝ) ^ 61 = (Q : ℝ) ^ 60 * Q := by ring
    nlinarith [h_matrix_eq_3 61 (by norm_num)]
  have v_le_bound_expr : 2 + √(12 * (K.ρ₀ : ℝ) + 8) ≤ K.decaying_lambda 60 :=
    hE ▸ sqrt_bound_on_lambda_over_P h.lam_ge_100.b_lower_bound (one_le_pow₀ h_q_plus_one_bound) z_sub_x_ne_zero is_homogeneous_2 hρ
  have h_sum_bound_2 : K.decaying_lambda 60 + 1 + K.lam_constant * √(n / K.k) ≤ 2 * K.decaying_lambda 60 := by
    have hnk : (n : ℝ) * (4 * ((Q : ℝ) ^ 60) ^ 2) ≤ K.k := by
      have hn : (n : ℝ) ≤ Q := hN.Q_geq_n
      have h_q_pow_pos_2 : (0 : ℝ) < (Q : ℝ) ^ 120 := by positivity
      rw [h_k_le_d, show ((Q : ℝ) ^ 60) ^ 2 = (Q : ℝ) ^ 120 by ring,
        show (Q : ℝ) ^ 122 = (Q : ℝ) ^ 120 * (Q * Q) by ring]
      nlinarith [mul_le_mul hn (by linarith : (4 : ℝ) ≤ Q) (by norm_num) (by linarith)]
    have product_valuation_bound_relation_valuation_construction : t ≤ t ^ b := le_self_pow₀ height_eq_one_when_in_ring (by have := h.lam_ge_100.b_lower_bound; omega)
    have h2 : 2 * (Q : ℝ) ^ 60 ≤ K.lam_constant := by linarith
    have := sqrt_ratio_bound_diophantine_approximation_construction h_q_pow_pos (by positivity) hnk h2
    rw [hE]
    linarith
  intro σ _ _ Z z α γ a y opaque_X_property_from_group_data
  have hfin : A.finite_step_range_condition y := opaque_X_property_from_group_data.rep.1.1
  obtain ⟨F⟩ := sieve_conclusion Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => -((v : ℕ) : ℤ) - 1) 0 opaque_X_property_from_group_data.indexed_family_indep
    opaque_X_property_from_group_data.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_le]; constructor <;> omega) h_k_pos hfin opaque_X_property_from_group_data.card_is_finite.1
  have h_theta_param : ∀ u : ℕ, F.valid_params_structure ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    opaque_X_property_from_group_data.sum_le.trans ((h_matrix_eq_3 28 (by norm_num)).trans (le_self_pow₀ height_eq_one_when_in_ring (by norm_num)))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    density_approximation_sieve.prove_prop_alias F S b C J t a _ _ _ ((u : ℤ), 1) h.num h.lam_ge_100 h.n_positive opaque_X_property_from_group_data.ne opaque_X_property_from_group_data.indexed_family_indep.1 hfin
      opaque_X_property_from_group_data.rep.2 hsum opaque_X_property_from_group_data.false_true_indicator_interleave ⟨h_k_pos, theorem_implies.trans (le_self_pow₀ height_eq_one_when_in_ring (by norm_num))⟩
      (theorem_implies.trans (le_self_pow₀ height_eq_one_when_in_ring (by norm_num))) hρ opaque_X_property_from_group_data.card_is_finite.2 (h_theta_param u) (cardinality_bound_exp_J hJ1 hu)
  refine ⟨fun u => F.extract_z_component ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  · have sieve_nonzero_cond : z γ - z α ≤ -t ^ 2 := by
      have := opaque_X_property_from_group_data.distance_p1X_2L
      change z γ + t ^ 2 ≤ z α at this
      linarith
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := exponential_decay_bound_diophantine_approximation_construction term_udqapp hJ1 exp_nilpotent_intertiner theorem_implies sieve_nonzero_cond
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have fib := evaluate_at_onepoint F S ((u : ℤ), 1) hfin (h_theta_param u)
    have eventually_nhdd := h_nonneg_invariance S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast h_k_pos.ne' : (K.k : ℝ≥0) ≠ 0)] at eventually_nhdd
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine h_approx_monotone S _ _ _ _ _ _ _ _ _ eventually_nhdd ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left h_sum_bound_2 (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · obtain ⟨τ₀, g_nonzero_tau, distance_bound_2, fin_d_bound⟩ := matrix_reduction F S hfin transfer_prop_a fun v => by omega
    have h_sum_bound_5 : F.height_bound_expression_translation_point_helpers S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simpa               using (Real.exp_pos J).le)).1
    have h_ae_nonsingular := hypothesis_component S τ₀ (J ^ (3 / 2 : ℝ)) 1 g_nonzero_tau one_pos fun s          => (distance_bound_2 s).trans h_sum_bound_5
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ K.μ := by
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 :=
        le_trans (by linarith [h.lam_ge_100.j_lower_bound_2]) (le_self_pow₀ hJ1                (by norm_num))
      change _ ≤ J ^ 6
      rw [div_one, show J ^ 6 = J ^ 2 * J ^ 4 by ring]
      nlinarith [sq_nonneg J]
    have hX : norm_from_origin (F.extract_z_component (0, 1)).shift_by_neg_mean / K.k ≤ K.ρ₀ := by
      rw [div_le_iff₀ (by positivity)]
      have := eisenstein_lattice_construction.proj_norm_le_norm_orthogonal_pair_lattice_steps_2 (evaluate_at_onepoint F S (0, 1) hfin (h_theta_param 0)).2.1
      push_cast at this
      linarith
    refine h_bundle_component S _ _ _ _ h_ae_nonsingular hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have boolean_component_weight : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        have := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := fin_d_bound q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [boolean_component_weight, NNReal.coe_natCast] at hs
      exact hs.trans (expanded_sqrt_inequality (Nat.one_le_cast.2 hm) from_membership hX                     (Nat.cast_nonneg _) hq v_le_bound_expr)

end construction_hypothesis

end multivariate_polynomial_homogeneous.scale_params
