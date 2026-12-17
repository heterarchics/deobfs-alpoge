module
public import Proofs.sieve_weighted_indicator
public import Proofs.crt_fiber_bijection
public import Proofs.sparse_sum_distance_bound
public import Proofs.rational_approx_predicate
public import Proofs.convex_sum_pairing_bounds
public import Proofs.measure_convolution_sieve
public import Proofs.uniform_independence_norm
public import Proofs.uniform_random_var_equiv
public import Proofs.admissible_density_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.path_x
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

private theorem group_order_times_T_power_bound (sc : sieve_parameter_context) (hT : zmod_equidistribution_main.sieve_condition sc) : sc.G ^ 20 * sc.T ^ 400 ≤ sc.ω.Λ := by
  have valuation_subring_integral : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have h_min_spec : 0 < sc.G := lt_of_lt_of_le valuation_subring_integral sc.t_upper_bound
  have he : sc.e ≤ (sc.T ^ 20)⁻¹ := by
    have := hT.2.2
    rwa [Real.rpow_neg valuation_subring_integral.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have h1 : sc.G * sc.T ^ 20 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ sc.chain_edge_lengths_positive]
    have : sc.e * sc.T ^ 20 ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]; exact he
    nlinarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 20
  calc sc.G ^ 20 * sc.T ^ 400 = (sc.G * sc.T ^ 20) ^ 20 := by ring
    _ ≤ (sc.G / sc.e) ^ 20 := h2
    _ ≤ sc.ω.Λ := sc.scale_bound


private theorem ratio_bound_eight {S B B' T Λ : ℝ} (hS : 1 ≤ S) (hT : 100 ≤ T) (h_lin_form_bound : B + B' ≤ 10 ^ 6 * S ^ 2) (hΛ : 10 ^ 8 * S ^ 3 * T ^ 8 ≤ Λ) :
    (B + B' + 2000 * S * (2 * S / (1 / T ^ 2))) / (1 / (8 * S * T ^ 4) * Λ) ≤ 1 / T ^ 2 := by
  have valuation_subring_integral : 0 < T := by linarith
  have hS0 : 0 < S := by linarith
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e1 : 2000 * S * (2 * S / (1 / T ^ 2)) = 4000 * S ^ 2 * T ^ 2 := by field_simp; ring
  have e2 : 1 / (8 * S * T ^ 4) * Λ = Λ / (8 * S * T ^ 4) := by ring
  rw [e1, e2, div_div_eq_mul_div, div_le_div_iff₀ h_norm_nonzero (by positivity)]
  have iterated_tower_bounds_2 : (10 : ℝ) ^ 4 ≤ T ^ 2 := by nlinarith
  have valuation_power_ratio_2 : 0 < T ^ 6 := by positivity
  have ceiling_quotient_formula : (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 4) * T ^ 2 ≤
      (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) := by
    have : (B + B' + 4000 * S ^ 2 * T ^ 2) ≤ 10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2 := by linarith
    have z_sub_x_ne_zero : 0 ≤ 8 * S * T ^ 6 := by positivity
    calc (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 4) * T ^ 2
        = (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this z_sub_x_ne_zero
  have degree_formula_local_embedding_approximation : (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) ≤ 10 ^ 8 * S ^ 3 * T ^ 8 := by
    have det_diophantine : 0 ≤ S ^ 3 * T ^ 6 := by positivity
    have : (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) =
        S ^ 3 * T ^ 6 * (8 * 10 ^ 6 + 32000 * T ^ 2) := by ring
    rw [this, show (10 : ℝ) ^ 8 * S ^ 3 * T ^ 8 = S ^ 3 * T ^ 6 * (10 ^ 8 * T ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) det_diophantine
  nlinarith

private theorem real_pow_one_thousandth_le_self {T : ℝ} (hT : 1 ≤ T) : T ^ (1 / 1000 : ℝ) ≤ T := by
  calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    _ = T := Real.rpow_one T


private theorem s_power_and_mixed_bounds {G T S : ℝ} (hT : 100 ≤ T) (h_ideal_gen_prop : T ≤ G) (h0 : 0 ≤ S) (hS : S ≤ 10 * G * T ^ 8) :
    S ^ 10 ≤ G ^ 20 * T ^ 400 ∧ 10 ^ 8 * S ^ 3 * T ^ 8 ≤ G ^ 20 * T ^ 400 := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G := by linarith
  have hc : (0 : ℝ) ≤ 10 * G * T ^ 8 := by positivity
  have hG : ∀ k : ℕ, k ≤ 20 → G ^ k ≤ G ^ 20 := fun k hk => pow_le_pow_right₀ wronskian_valuation_bounds_2 hk
  have h_cd_positive : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b h => pow_le_pow_right₀ analytic_approx h
  have lam_ge_hundred : ∀ k : ℕ, (100 : ℝ) ^ k ≤ T ^ k := fun k => pow_le_pow_left₀ (by norm_num) hT k
  constructor
  · calc S ^ 10 ≤ (10 * G * T ^ 8) ^ 10 := pow_le_pow_left₀ h0 hS 10
      _ = G ^ 10 * (10 ^ 10 * T ^ 80) := by ring
      _ ≤ G ^ 20 * (T ^ 320 * T ^ 80) := by
          refine mul_le_mul (hG 10 (by norm_num)) ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (10 : ℝ) ^ 10 ≤ 100 ^ 320 :=
                (show (10 : ℝ) ^ 10 = 100 ^ 5 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) (by norm_num)
            _ ≤ T ^ 320 := lam_ge_hundred 320
      _ = G ^ 20 * T ^ 400 := by ring
  · calc 10 ^ 8 * S ^ 3 * T ^ 8 ≤ 10 ^ 8 * (10 * G * T ^ 8) ^ 3 * T ^ 8 := by
          gcongr
      _ = G ^ 3 * (10 ^ 11 * T ^ 32) := by ring
      _ ≤ G ^ 20 * (T ^ 368 * T ^ 32) := by
          refine mul_le_mul (hG 3 (by norm_num)) ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (10 : ℝ) ^ 11 ≤ 100 ^ 368 :=
                le_trans (by norm_num : (10 : ℝ) ^ 11 ≤ 100 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))
            _ ≤ T ^ 368 := lam_ge_hundred 368
      _ = G ^ 20 * T ^ 400 := by ring

private theorem sqrt_inverse_simplified {S T : ℝ} (hS : 0 < S) (hT : 0 < T) : √(8 * S * (1 / (8 * S * T ^ 4))) = 1 / T ^ 2 := by
  have : 8 * S * (1 / (8 * S * T ^ 4)) = (1 / T ^ 2) ^ 2 := by field_simp
  rw [this, Real.sqrt_sq (by positivity)]

private theorem smul_distributes_over_binary_op {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (g : equiv_relabeling_as_monodromy_matrix) (a b : W.M.F) :
    g • a ⊞₂ g • b = g • (a ⊞₂ b) := by
  simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action]

private theorem complex_fraction_sum_bound {T G Λ : ℝ} (analytic_approx : 100 ≤ T) (h_ideal_gen_prop : T ≤ G) (hΛ : G ^ 20 * T ^ 400 ≤ Λ) :
    (T ^ 8 + G + 2000 * (T ^ 8 + G + 1) * (2 * (T ^ 8 + G + 1) / (1 / T ^ 2))) /
        (1 / (8 * (T ^ 8 + G + 1) * T ^ 4) * Λ) +
      (G + 10 ^ 5 * (T ^ 8 + G) ^ 2 + 2000 * (G + 2 * (T ^ 8 + G) + 1) *
          (2 * (G + 2 * (T ^ 8 + G) + 1) / (1 / T ^ 2))) /
        (1 / (8 * (G + 2 * (T ^ 8 + G) + 1) * T ^ 4) * Λ) +
      (G + 10 ^ 5 * (T ^ 8 + G) ^ 2 + 2000 * (G + 2 * (T ^ 8 + G) + 1) *
          (2 * (G + 2 * (T ^ 8 + G) + 1) / (1 / T ^ 2))) /
        (1 / (8 * (G + 2 * (T ^ 8 + G) + 1) * T ^ 4) * Λ) ≤ 2 / T := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_min_spec : 0 < G := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G := by linarith
  have one_le_pow_eight : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
  have h_pow_mul_le : T ^ 8 ≤ G * T ^ 8 := le_mul_of_one_le_left (by positivity) wronskian_valuation_bounds_2
  have h_le_mul_4 : G ≤ G * T ^ 8 := le_mul_of_one_le_right h_min_spec.le one_le_pow_eight
  set S₁ := T ^ 8 + G + 1 with hS₁
  set S₂ := T ^ 8 + G with hS₂
  set S₃ := G + 2 * S₂ + 1 with h_product_condition
  have h_s1_ge_one : 1 ≤ S₁ := by rw [hS₁]; linarith
  have h_s2_ge_one_2 : 1 ≤ S₂ := by rw [hS₂]; linarith
  have h_s2_le_s3 : S₂ ≤ S₃ := by rw [h_product_condition]; linarith
  have s_power_mixed_bnd := s_power_and_mixed_bounds analytic_approx h_ideal_gen_prop (by linarith) (show S₁ ≤ 10 * G * T ^ 8 by rw [hS₁]; linarith)
  have h_power_mixed_bound := s_power_and_mixed_bounds analytic_approx h_ideal_gen_prop (by linarith) (show S₃ ≤ 10 * G * T ^ 8 by rw [h_product_condition, hS₂]; linarith)
  have hB₁ : T ^ 8 + G ≤ 10 ^ 6 * S₁ ^ 2 := by
    have drop_first_var_aeval : T ^ 8 + G ≤ S₁ := by rw [hS₁]; linarith
    have ceiling_quotient_formula : S₁ ≤ S₁ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) h_s1_ge_one
    have degree_formula_local_embedding_approximation : 0 ≤ S₁ ^ 2 := sq_nonneg _
    linarith
  have h_b3_exists : G + 10 ^ 5 * S₂ ^ 2 ≤ 10 ^ 6 * S₃ ^ 2 := by
    have ceiling_quotient_formula : S₂ ^ 2 ≤ S₃ ^ 2 := pow_le_pow_left₀ (by linarith) h_s2_le_s3 2
    have degree_formula_local_embedding_approximation : G ≤ S₂ := by rw [hS₂]; linarith
    have unit_shift_lemma : S₂ ≤ S₂ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) h_s2_ge_one_2
    linarith
  have s1 := ratio_bound_eight (S := S₁) (B := T ^ 8) (B' := G) (Λ := Λ) h_s1_ge_one analytic_approx hB₁ (s_power_mixed_bnd.2.trans hΛ)
  have s2 := ratio_bound_eight (S := S₃) (B := G) (B' := 10 ^ 5 * S₂ ^ 2) (Λ := Λ) (by linarith) analytic_approx h_b3_exists (h_power_mixed_bound.2.trans hΛ)
  have eval_rename_sum_inr_eq_aeval_map : 3 / T ^ 2 ≤ 2 / T := by
    rw [div_le_div_iff₀ (by positivity) valuation_subring_integral]
    have := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ 2 * T by linarith) valuation_subring_integral.le
    nlinarith
  have bounded_rational_projection_from_linear_map : 1 / T ^ 2 + 1 / T ^ 2 + 1 / T ^ 2 = 3 / T ^ 2 := by ring
  linarith

private theorem dist_triangle_via_binary_op {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {L a u v z : X} {c₁ c₂ : ℝ}
    (h₁ : dist L (a ⊞₂ u) ≤ c₁) (h₂ : dist u (v ⊞₂ z) ≤ c₂) : dist L (a ⊞₂ (v ⊞₂ z)) ≤ c₁ + c₂ := by
  have k := normed_smul_metric_space.op_lipschitz a u a (v ⊞₂ z)
  rw [dist_self, zero_add] at k
  linarith [dist_triangle L (a ⊞₂ u) (a ⊞₂ (v ⊞₂ z))]

private theorem linear_bound_in_o_and_T {o T : ℝ} (ho : 0 ≤ o) (analytic_approx : 100 ≤ T) :
    2 * (o + (o + 2 / T ^ 2) + 4 * (1 / T ^ 2)) + 1 / T ^ 2 + (2 * (1 / T ^ 2 + o + 4 * (1 / T ^ 2)) + 1 / T ^ 2) ≤
      60 * o + 61 / T := by
  have valuation_subring_integral : 0 < T := by linarith
  have e : 2 * (o + (o + 2 / T ^ 2) + 4 * (1 / T ^ 2)) + 1 / T ^ 2 +
      (2 * (1 / T ^ 2 + o + 4 * (1 / T ^ 2)) + 1 / T ^ 2) = 6 * o + 24 / T ^ 2 := by ring
  have bounded_height_and_index_main_implication : 24 / T ^ 2 ≤ 61 / T := by
    rw [div_le_div_iff₀ (by positivity) valuation_subring_integral]
    have := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ 61 * T by linarith) valuation_subring_integral.le
    nlinarith
  linarith

theorem main_approximation_distance_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc)
    (h_derivation_in : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {ξ : approximation_data_field_sieve_construction w (∀ α, ZMod (Q α))} {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))}
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_xi_in_r : matrix_word_data.shift_invariance_bounds ξ sc.G sc.G o) (hyR : matrix_word_data.shift_invariance_bounds y sc.G sc.G o) :
    sc.ω.weight_exception_sum_bound (2 / sc.T) fun P => ∀ (A : product_finite_type → ∀ α, ZMod (Q α)) (X : product_finite_type → ∀ α, ZMod (q α)),
      uniform_random_variable (fun o => (A o, X o)) →
      dist (w.A.field_map P (ξ.Y A ⊞₂ (approximation_data_field_sieve_construction.cycle_add (approximation_data_field_sieve_construction.iInf_mem_x fun _ : σ => approximation_data_field_sieve_construction.scaled_cycle θ) y).Y X))
        (w.A.field_map P (ξ.Y A) ⊞₂ (matrix_patch (w.A.res P) (fun α o => X o α) (fun _ => θ) ⊞₂ w.A.field_map P (y.Y X))) ≤
          60 * o + 61 / sc.T ∧
      dist (w.A.field_map P (ξ.Y (fun o => zmod_shift_add (A o) (X o)) ⊞₂ (approximation_data_field_sieve_construction.cycle_add (approximation_data_field_sieve_construction.iInf_mem_x fun _ : σ => approximation_data_field_sieve_construction.scaled_cycle θ) y).Y X))
        (w.A.field_map P (ξ.Y (fun o => zmod_shift_add (A o) (X o))) ⊞₂
          (matrix_patch (w.A.res P) (fun α o => X o α) (fun _ => θ) ⊞₂ w.A.field_map P (y.Y X))) ≤ 60 * o + 61 / sc.T := by
  classical
  have analytic_approx : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have h_min_spec : 0 < sc.G := by linarith
  have hΛ := group_order_times_T_power_bound sc hT
  have h_o_le_sqrt_inv : o ≤ sc.T ^ (-(1 / 2 : ℝ)) := ho
  have h_t_upper_bound : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := real_pow_one_thousandth_le_self (by linarith)
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := exists_independent_rename ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) (Z := fun _ : product_finite_type => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A₀ : product_finite_type → ∀ α, ZMod (Q α) := fun o => (Z o).1 with h_a_zero
  set X₀ : product_finite_type → ∀ α, ZMod (q α) := fun o => (Z o).2 with h_x0_def
  have h_mul_le_16 : uniform_random_variable fun o => (A₀ o, X₀ o) := one_point_weighted_sum_probabilistic_independence_bounds
  have hA : uniform_random_variable A₀ := indep_fst h_mul_le_16
  have hX : uniform_random_variable X₀ := pair_independent_snd h_mul_le_16
  have hA' : uniform_random_variable fun o => zmod_shift_add (A₀ o) (X₀ o) := (zmod_crt_projection_bijections.decompose_and_bound_collisions 1 h_mul_le_16).1
  have h_o_nonneg : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := h_xi_in_r A₀ hA
    exact dist_nonneg.trans hz
  set m₀ := matrix_patch w.A.toadmissible_structure_entropy_decomposition_determinant (fun α o => X₀ o α) (fun _ => θ) with hm₀
  have h_spectral_bound : ∃ a : ℚ, a ≠ 0 ∧ a ≠ 1 := ⟨2, by norm_num, by norm_num⟩
  have hI : mutually_independent fun α (o : product_finite_type) => X₀ o α := ((indep_pi_iff (E := fun α o => X₀ o α)).1 hX).2
  have weak_diff_bound : ∀ α, uniform_random_variable fun o => X₀ o α := ((indep_pi_iff (E := fun α o => X₀ o α)).1 hX).1
  have hL : ∀ α, Loc fun o => X₀ o α := fun α => (weak_diff_bound α).1
  have h_red : norm_from_origin m₀ ≤ sc.T ^ 2 := by
    have h1 : norm_from_origin m₀ ^ 2 = ∑ α, (θ : ℝ) * θ * H (fun o => X₀ o α) := by
      rw [← norm_sq_eq_sq_norm]; exact pairing_of_weighted_sums_formula w.A.toadmissible_structure_entropy_decomposition_determinant h_spectral_bound hI hL _ _
    have h2 : ∀ α, (θ : ℝ) * θ * H (fun o => X₀ o α) ≤ sc.T * sc.T * sc.T := by
      intro α
      rw [uniform_random_variable.H (weak_diff_bound α), ZMod.card]
      have h_last_bound_3 : 0 ≤ Real.log (q α) := Real.log_natCast_nonneg _
      have h_eventually_3 : (θ : ℝ) ≤ sc.T := hθ.trans h_t_upper_bound
      have := mul_le_mul (mul_le_mul h_eventually_3 h_eventually_3 θ.coe_nonneg valuation_subring_integral.le) ((hlq α).trans h_t_upper_bound) h_last_bound_3 (by positivity)
      exact this
    have h3 : norm_from_origin m₀ ^ 2 ≤ (sc.T ^ 2) ^ 2 := by
      rw [h1]
      calc ∑ α, (θ : ℝ) * θ * H (fun o => X₀ o α) ≤ ∑ _α : σ, sc.T * sc.T * sc.T := Finset.sum_le_sum fun α _ => h2 α
        _ = (Fintype.card σ : ℝ) * (sc.T * sc.T * sc.T) := by simp
        _ ≤ sc.T * (sc.T * sc.T * sc.T) := mul_le_mul_of_nonneg_right (h_derivation_in.trans h_t_upper_bound) (by positivity)
        _ = (sc.T ^ 2) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).1 h3
  obtain ⟨single_element_monomial, hxP, hxF⟩ := tower_eval_bound (A := w.A) (fun _ : σ => θ) hX
  have iterated_tower_bounds_2 : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hm : w.approximation_sequence m₀ (sc.T ^ 8) (sc.T ^ 8) (1 / sc.T ^ 2) := by
    have h := bound_from_dim w hxP (N := sc.T ^ 2) (e := 1 / sc.T ^ 3) iterated_tower_bounds_2 (by positivity)
      (by rw [div_le_one (by positivity)]; nlinarith) (by rw [hxF]; exact h_red)
    rw [hxF] at h
    refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w h ?_ ?_ ?_
    · rw [div_div_eq_mul_div, div_one]
      have : (10 : ℝ) ≤ sc.T := by linarith
      calc 10 * (sc.T ^ 2) ^ 2 * sc.T ^ 3 = 10 * sc.T ^ 7 := by ring
        _ ≤ sc.T * sc.T ^ 7 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = sc.T ^ 8 := by ring
    · have reduction_coordinate_height_dichotomy : (4000 : ℝ) ≤ sc.T ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num) analytic_approx 6]
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  set S₁ : ℝ := sc.T ^ 8 + sc.G + 1 with hS₁
  set S₂ : ℝ := sc.T ^ 8 + sc.G with hS₂
  set S₃ : ℝ := sc.G + 2 * S₂ + 1 with h_product_condition
  have cast_expansion_eq : sc.T ^ 2 ≤ sc.T ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hδ1 : 1 / sc.T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact iterated_tower_bounds_2
  have gram_determinant_properties := main_construction_data_additive_combinatorics_sieve.dist_bound_modular_sum w hm (hyR X₀ hX) (δ := 1 / sc.T ^ 2) (S := S₁)
    (K := 1 / (8 * S₁ * sc.T ^ 4)) (by positivity) (by rw [hS₁]; linarith) (by rw [hS₁]; nlinarith)
    (by positivity) sc.ω
  have monomial_degree_lt : w.approximation_sequence (m₀ ⊞₂ y.Y X₀) (2 * S₂) (10 ^ 5 * S₂ ^ 2) (o + 2 / sc.T ^ 2) := by
    have lam_ge_hundred : (100 : ℝ) ≤ S₂ := by rw [hS₂]; nlinarith
    have h_s_ge_ten : S₂ ^ 10 ≤ sc.ω.Λ := by
      refine le_trans ?_ hΛ
      exact (s_power_and_mixed_bounds analytic_approx h_ideal_gen_prop (by rw [hS₂]; positivity) (by rw [hS₂]; nlinarith)).1
    have h := spectral_character_approximation.canonical_submodule_pair.approximation_bounds.addition_of_bounded_elements (w := w) sc.ω lam_ge_hundred (by rw [hS₂]; linarith)
      (by rw [hS₂]; nlinarith) (by rw [hS₂]; linarith) (by rw [hS₂]; nlinarith) h_s_ge_ten hm (hyR X₀ hX)
    refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w h ?_ ?_ ?_
    · have : 1 / S₂ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      rw [hS₂] at this ⊢; linarith
    · have hl : Real.log S₂ ≤ S₂ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h_last_bound_3 : 0 ≤ Real.log S₂ := Real.log_nonneg (by linarith)
      have k : 10 ^ 4 * (sc.T ^ 8 + sc.G + 1) * Real.log S₂ ≤ 10 ^ 4 * (2 * S₂) * S₂ := by
        have : sc.T ^ 8 + sc.G + 1 ≤ 2 * S₂ := by rw [hS₂]; linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left this (by norm_num)) hl h_last_bound_3 (by positivity)
      rw [hS₂] at k ⊢; nlinarith
    · have : 1 / S₂ ≤ 1 / sc.T ^ 2 := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; rw [hS₂]; linarith
      have e2 : 2 / sc.T ^ 2 = 1 / sc.T ^ 2 + 1 / sc.T ^ 2 := by ring
      linarith
  have M2 := main_construction_data_additive_combinatorics_sieve.dist_bound_modular_sum w (h_xi_in_r A₀ hA) monomial_degree_lt (δ := 1 / sc.T ^ 2) (S := S₃)
    (K := 1 / (8 * S₃ * sc.T ^ 4)) (by positivity) (by rw [h_product_condition]; nlinarith) (by rw [h_product_condition]; linarith)
    (by positivity) sc.ω
  have nilpotent_matrix_norm_bounds := main_construction_data_additive_combinatorics_sieve.dist_bound_modular_sum w (h_xi_in_r _ hA') monomial_degree_lt (δ := 1 / sc.T ^ 2) (S := S₃)
    (K := 1 / (8 * S₃ * sc.T ^ 4)) (by positivity) (by rw [h_product_condition]; nlinarith) (by rw [h_product_condition]; linarith)
    (by positivity) sc.ω
  have h_s1_nonneg : 0 < S₁ := by rw [hS₁]; positivity
  have h_s3_pos : 0 < S₃ := by rw [h_product_condition, hS₂]; positivity
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω gram_determinant_properties M2) nilpotent_matrix_norm_bounds)
    (complex_fraction_sum_bound analytic_approx h_ideal_gen_prop hΛ) ?_
  rintro P - ⟨⟨h1, h2⟩, h3⟩ A X hU
  rw [sqrt_inverse_simplified h_s1_nonneg valuation_subring_integral] at h1
  rw [sqrt_inverse_simplified h_s3_pos valuation_subring_integral] at h2 h3
  have hb : ∀ a : w.A.M.F,
      dist (w.A.field_map P (a ⊞₂ (m₀ ⊞₂ y.Y X₀))) (w.A.field_map P a ⊞₂ w.A.field_map P (m₀ ⊞₂ y.Y X₀)) ≤
        2 * (o + (o + 2 / sc.T ^ 2) + 4 * (1 / sc.T ^ 2)) + 1 / sc.T ^ 2 →
      dist (w.A.field_map P (a ⊞₂ (m₀ ⊞₂ y.Y X₀))) (w.A.field_map P a ⊞₂ (w.A.field_map P m₀ ⊞₂ w.A.field_map P (y.Y X₀))) ≤
        60 * o + 61 / sc.T :=
    fun a ha => (dist_triangle_via_binary_op ha h1).trans (linear_bound_in_o_and_T h_o_nonneg analytic_approx)
  obtain ⟨g, hgA, h_g_le_x⟩ := uniform_random_variable.conj_pair_local (E₀ := A₀) (w_target := X₀) h_mul_le_16 hU
  subst hgA h_g_le_x
  have indep_transfer : uniform_random_variable (loc_action g X₀) := pair_independent_snd hU
  have h_i_max : mutually_independent fun α (o : product_finite_type) => loc_action g X₀ o α := ((indep_pi_iff (E := fun α o => loc_action g X₀ o α)).1 indep_transfer).2
  have h_indicator_sum : ∀ α, Loc fun o => loc_action g X₀ o α :=
    fun α => (((indep_pi_iff (E := fun α o => loc_action g X₀ o α)).1 indep_transfer).1 α).1
  have teichmuller_lift_one_teichmuller_lift_aggregation : (approximation_data_field_sieve_construction.cycle_add (approximation_data_field_sieve_construction.iInf_mem_x fun _ : σ => approximation_data_field_sieve_construction.scaled_cycle θ) y).Y (loc_action g X₀) = g • (m₀ ⊞₂ y.Y X₀) :=
    ((approximation_data_field_sieve_construction.cycle_add (approximation_data_field_sieve_construction.iInf_mem_x fun _ : σ => approximation_data_field_sieve_construction.scaled_cycle θ) y).eqv g X₀ hX).symm
  have em : matrix_patch (w.A.res P) (fun α o => loc_action g X₀ o α) (fun _ => θ) = g • w.A.field_map P m₀ := by
    rw [← projection_commutes_with_smul_probabilistic_independence_bounds_3, ← prime_product_commutation w P h_i_max h_indicator_sum]
    congr 1
    exact ((approximation_data_field_sieve_construction.iInf_mem_x (w := w) (Γ := fun α => ZMod (q α)) fun _ => approximation_data_field_sieve_construction.scaled_cycle θ).eqv g X₀ hX).symm
  have eval_mv_poly_map : y.Y (loc_action g X₀) = g • y.Y X₀ := (y.eqv g X₀ hX).symm
  have eA : ξ.Y (loc_action g A₀) = g • ξ.Y A₀ := (ξ.eqv g A₀ hA).symm
  have bound_via_sequence_A : ξ.Y (fun o => zmod_shift_add (loc_action g A₀ o) (loc_action g X₀ o)) = g • ξ.Y (fun o => zmod_shift_add (A₀ o) (X₀ o)) :=
    (ξ.eqv g _ hA').symm
  rw [teichmuller_lift_one_teichmuller_lift_aggregation, em, eval_mv_poly_map, eA, bound_via_sequence_A]
  simp only [projection_commutes_with_smul_probabilistic_independence_bounds_3, smul_distributes_over_binary_op, _root_.dist_smul]
  exact ⟨hb _ h2, hb _ h3⟩

end spectral_character_approximation.path_x
